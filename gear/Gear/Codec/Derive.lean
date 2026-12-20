module

public meta import Lean.Elab.Command
import Lean.Exception

public meta section

namespace Gear.Codec.Derive
open Lean Elab Command

private def gen (n : Name) : CommandElabM (Array String) := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | throwError "derive_codec: {n} is not an inductive type"
  unless iv.numParams == 0 && iv.numIndices == 0 do throwError "derive_codec: {n} has parameters or indices"
  unless iv.ctors.length ≤ 256 do throwError "derive_codec: {n} has more than 256 constructors"
  let one := iv.ctors.length == 1
  let tn := n.toString (escape := true)
  let mut putAlts := ""
  let mut getAlts := ""
  let mut body1 := ""
  let mut fields := false
  for (c, i) in iv.ctors.zipIdx do
    let some (.ctorInfo ci) := env.find? c | throwError "derive_codec: {c} is not a constructor"
    let xs := (List.range ci.numFields).map (s!"x{·}")
    fields := fields || ci.numFields > 0
    let pat := s!"@{c.toString (escape := true)}" ++ String.join (xs.map (" " ++ ·))
    let puts := (if one then [] else [s!"Gear.Codec.putTag {i}"]) ++ xs.map (s!"Gear.Codec.Codec.put {·}")
    let put := match puts.reverse with
      | [] => "fun b => b"
      | last :: rest => rest.foldl (fun acc p => s!"Gear.Codec.seq ({p}) ({acc})") last
    putAlts := putAlts ++ s!"\n  | {pat} => {put}"
    let body := String.join (xs.map (s!"let {·} ← Gear.Codec.Codec.get n; ")) ++ s!"pure ({pat})"
    getAlts := getAlts ++ s!"\n    | {i} => do {body}"
    body1 := s!"do {body}"
  let get := if one then body1 else
    s!"Gear.Codec.getTag >>= fun t => match t with{getAlts}\n    | _ => Gear.Codec.Dec.fail"
  return #[s!"def _root_.{tn}.codecPut : {tn} → ByteArray → ByteArray{putAlts}",
    s!"def _root_.{tn}.codecGet ({if fields then "n" else "_n"} : Nat) : Gear.Codec.Dec {tn} :=\n  {get}",
    s!"instance : Gear.Codec.Codec {tn} := ⟨{tn}.codecPut, {tn}.codecGet⟩"]

private def spelt (n : Name) : String := n.toString (escape := true)

private def nests (e : Expr) : Bool :=
  e.isAppOfArity ``List 1 || e.isAppOfArity ``Array 1 || e.isAppOfArity ``Option 1 || e.isAppOfArity ``Prod 2

private def mentions (blk : Array Name) (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && blk.contains x.constName).isSome

private partial def spell (e : Expr) : Except String String :=
  match e.cleanupAnnotations with
  | .const c _ => .ok s!"(@_root_.{spelt c})"
  | .lit (.natVal k) => .ok (toString k)
  | .lit (.strVal s) => .ok s.quote
  | e@(.app ..) => do
    let some c := e.getAppFn.constName? | .error s!"{e}"
    let args ← e.getAppArgs.mapM spell
    .ok s!"(@_root_.{spelt c}{String.join (args.toList.map (" " ++ ·))})"
  | e => .error s!"{e}"

private def fieldTys (ci : ConstructorVal) : List Expr :=
  go ci.type ci.numFields
where
  go : Expr → Nat → List Expr
    | .forallE _ d b _, k + 1 => d.cleanupAnnotations :: go b k
    | _, _ => []

private partial def nest (blk : Array Name) (owner : Name) (aux : Array Expr) (e : Expr) : Except String (Array Expr) := do
  let e := e.cleanupAnnotations
  if !mentions blk e || (e.isConst && blk.contains e.constName) then return aux
  if e.hasLooseBVars then throw s!"a field of {owner} has a type that mentions the block and depends on another field"
  unless nests e do
    throw s!"a field of {owner} nests the block in {e}: only List, Array, Option and pairs are supported"
  let mut aux ← e.getAppArgs.foldlM (nest blk owner) aux
  if e.isAppOfArity ``Array 1 then
    let l := mkApp (.const ``List e.getAppFn.constLevels!) e.appArg!
    unless aux.contains l do aux := aux.push l
  unless aux.contains e do aux := aux.push e
  return aux

private partial def putOf (blk : Array Name) (aux : Array Expr) (auxN : Nat → String) (e : Expr) (v : String) : String :=
  let e := e.cleanupAnnotations
  if e.isConst && blk.contains e.constName then s!"({spelt e.constName}.codecPut {v})"
  else if !mentions blk e then s!"(Gear.Codec.Codec.put {v})"
  else
    let i := aux.idxOf e
    if e.isAppOfArity ``List 1 then s!"(Gear.Codec.seq (Gear.Codec.putNat (List.length {v})) ({auxN i} {v}))"
    else if e.isAppOfArity ``Array 1 then s!"(Gear.Codec.seq (Gear.Codec.putNat (Array.size {v})) ({auxN i} {v}))"
    else s!"({auxN i} {v})"

private partial def getOf (blk : Array Name) (recN : Nat → String) (e : Expr) : String :=
  let e := e.cleanupAnnotations
  if e.isConst && blk.contains e.constName then recN (blk.idxOf e.constName)
  else if !mentions blk e then "(Gear.Codec.Codec.get n)"
  else
    let args := e.getAppArgs.map (getOf blk recN)
    if e.isAppOfArity ``List 1 then s!"(Gear.Codec.getList {args[0]!})"
    else if e.isAppOfArity ``Array 1 then s!"(Gear.Codec.getArray {args[0]!})"
    else if e.isAppOfArity ``Option 1 then s!"(Gear.Codec.getOption {args[0]!})"
    else s!"(Gear.Codec.getPair {args[0]!} {args[1]!})"

private partial def leafy (blk : Array Name) (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isConst && blk.contains e.constName then false
  else if !mentions blk e then true
  else e.getAppArgs.any (leafy blk)

private partial def recsUsed (blk : Array Name) (e : Expr) : Array Nat :=
  let e := e.cleanupAnnotations
  if e.isConst && blk.contains e.constName then #[blk.idxOf e.constName]
  else if !mentions blk e then #[]
  else e.getAppArgs.foldl (fun acc a => acc ++ recsUsed blk a) #[]

private def genBlock (blk : Array Name) : CommandElabM (Array String) := do
  let env ← getEnv
  let mut ivs := #[]
  for n in blk do
    let some (.inductInfo iv) := env.find? n | throwError "derive_codec: {n} is not an inductive type"
    unless iv.numParams == 0 && iv.numIndices == 0 do throwError "derive_codec: {n} has parameters or indices"
    unless iv.ctors.length ≤ 256 do throwError "derive_codec: {n} has more than 256 constructors"
    unless iv.ctors.length > 0 do throwError "derive_codec: {n} has no constructors"
    let mut cs := #[]
    for c in iv.ctors do
      let some (.ctorInfo ci) := env.find? c | throwError "derive_codec: {c} is not a constructor"
      cs := cs.push ci
    ivs := ivs.push (n, cs)
  let mut aux : Array Expr := #[]
  for (n, cs) in ivs do
    for ci in cs do
      for d in fieldTys ci do
        match nest blk n aux d with
        | .ok a => aux := a
        | .error e => throwError "derive_codec: {e}"
  let head := spelt blk[0]!
  let auxN := fun (i : Nat) => s!"{head}.codecPutNest{i}"
  let k := blk.size
  let recN := fun (j : Nat) => if k == 1 then "rec" else s!"rec{j}"
  let single := (ivs.filter (·.2.size == 1)).size
  let mut puts := #[]
  for (n, cs) in ivs do
    let tn := spelt n
    let one := cs.size == 1
    let mut alts := ""
    for (ci, i) in cs.zipIdx do
      let tys := fieldTys ci
      let xs := (List.range tys.length).map (s!"x{·}")
      let pat := s!"@{spelt ci.name}" ++ String.join (xs.map (" " ++ ·))
      let ps := (if one then [] else [s!"(Gear.Codec.putTag {i})"]) ++ (tys.zip xs).map fun (t, x) => putOf blk aux auxN t x
      let put := match ps.reverse with
        | [] => "fun b => b"
        | last :: rest => rest.foldl (fun acc p => s!"Gear.Codec.seq {p} ({acc})") last
      alts := alts ++ s!"\n  | {pat} => {put}"
    puts := puts.push s!"def _root_.{tn}.codecPut : {tn} → ByteArray → ByteArray{alts}\ntermination_by structural x => x"
  for (e, i) in aux.zipIdx do
    let sig ← match spell e with
      | .ok s => pure s
      | .error s => throwError "derive_codec: cannot spell the type {s} nested in {blk[0]!}"
    let args := e.getAppArgs
    let alts :=
      if e.isAppOfArity ``List 1 then
        s!"\n  | [] => fun b => b\n  | y :: ys => Gear.Codec.seq {putOf blk aux auxN args[0]! "y"} ({auxN i} ys)"
      else if e.isAppOfArity ``Array 1 then
        s!"\n  | ⟨ys⟩ => {auxN (aux.idxOf (mkApp (.const ``List e.getAppFn.constLevels!) args[0]!))} ys"
      else if e.isAppOfArity ``Option 1 then
        s!"\n  | none => Gear.Codec.putTag 0\n  | some y => Gear.Codec.seq (Gear.Codec.putTag 1) {putOf blk aux auxN args[0]! "y"}"
      else
        s!"\n  | (y, z) => Gear.Codec.seq {putOf blk aux auxN args[0]! "y"} {putOf blk aux auxN args[1]! "z"}"
    puts := puts.push s!"def _root_.{auxN i} : {sig} → ByteArray → ByteArray{alts}\ntermination_by structural x => x"
  let putCmd := if puts.size == 1 then puts[0]! else "mutual\n" ++ "\n".intercalate puts.toList ++ "\nend"
  let mut ks := #[]
  let mut gets := #[]
  let mut insts := #[]
  for (n, cs) in ivs do
    let tn := spelt n
    let one := cs.size == 1
    let used := cs.foldl (fun acc ci => (fieldTys ci).foldl (fun acc t => acc ++ recsUsed blk t) acc) #[]
    let leaf := cs.any fun ci => (fieldTys ci).any (leafy blk)
    let recs := String.join <| (List.range k).map fun j =>
      s!" ({if used.contains j then recN j else "_"} : Gear.Codec.Dec {spelt blk[j]!})"
    let nb := if leaf then "n" else "_"
    let bodies := cs.toList.map fun ci =>
      let tys := fieldTys ci
      let xs := (List.range tys.length).map (s!"x{·}")
      let pat := s!"@{spelt ci.name}" ++ String.join (xs.map (" " ++ ·))
      "do " ++ String.join ((tys.zip xs).map fun (t, x) => s!"let {x} ← {getOf blk recN t}; ") ++ s!"pure ({pat})"
    if one then
      ks := ks.push s!"@[inline] def _root_.{tn}.codecGetK{recs} ({nb} : Nat) : Gear.Codec.Dec {tn} :=\n  {bodies[0]!}"
    else
      let alts := String.join (bodies.zipIdx.map fun (b, i) => s!"\n  | {i} => {b}")
      ks := ks.push s!"@[inline] def _root_.{tn}.codecGetK{recs} ({nb} t : Nat) : Gear.Codec.Dec {tn} :=\n  match t with{alts}\n  | _ => Gear.Codec.Dec.fail"
    let call := s!"{tn}.codecGetK" ++ String.join ((List.range k).map fun j => s!" ({spelt blk[j]!}.codecGet n)") ++ " n"
    let step := if one then call else s!"Gear.Codec.getTag >>= fun t => {call} t"
    gets := gets.push s!"def _root_.{tn}.codecGet : Nat → Gear.Codec.Dec {tn}\n  | 0 => Gear.Codec.Dec.fail\n  | n + 1 => {step}\ntermination_by structural n => n"
    insts := insts.push <| if single == 0 then s!"instance : Gear.Codec.Codec {tn} := ⟨{tn}.codecPut, {tn}.codecGet⟩"
      else s!"instance : Gear.Codec.Codec {tn} := ⟨{tn}.codecPut, fun n => {tn}.codecGet ({single + 1} * (n + 1))⟩"
  let getCmd := if gets.size == 1 then gets[0]! else "mutual\n" ++ "\n".intercalate gets.toList ++ "\nend"
  return #[putCmd] ++ ks ++ #[getCmd] ++ insts

private def withInfo (i : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node i k (args.map (withInfo i))
  | .atom _ v => .atom i v
  | .ident _ raw v pre => .ident i raw v pre
  | .missing => .missing

elab "derive_codec " ids:ident+ : command => do
  let mut done : NameSet := {}
  for id in ids do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    if done.contains n then continue
    let some (.inductInfo iv) := (← getEnv).find? n | throwError "derive_codec: {n} is not an inductive type"
    let block := iv.all.length > 1 || iv.isRec || iv.isNested
    if block then done := iv.all.foldl NameSet.insert done
    for s in ← if block then genBlock iv.all.toArray else gen n do
      match Parser.runParserCategory (← getEnv) `command s with
      | .ok stx => elabCommand (withInfo (SourceInfo.fromRef id) stx)
      | .error e => throwError "derive_codec: {n}: {e}\n{s}"

end Gear.Codec.Derive
