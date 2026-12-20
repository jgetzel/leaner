module

public meta import Lean.Elab.Command
import Lean.Exception

public meta section

namespace Gear.Text.Derive
open Lean Elab Command

private def spelt (n : Name) : String := n.toString (escape := true)

private def short (c : Name) : String := match c with
  | .str _ s => s
  | n => n.toString

private def seqs (ps : List String) : String :=
  match ps.reverse with
  | [] => "fun s => s"
  | last :: rest => rest.foldl (fun acc p => s!"Gear.Text.seq {p} ({acc})") last

private def lit (s : String) : String := s!"(Gear.Text.lit {s.quote})"

private def fieldTys (ci : ConstructorVal) : List Expr :=
  go ci.type ci.numFields
where
  go : Expr → Nat → List Expr
    | .forallE _ d b _, k + 1 => d.cleanupAnnotations :: go b k
    | _, _ => []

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

private def ctorPut (ci : ConstructorVal) (put : Expr → String → String) : String :=
  let tys := fieldTys ci
  let xs := (List.range tys.length).map (s!"x{·}")
  let pat := s!"@{spelt ci.name}" ++ String.join (xs.map (" " ++ ·))
  let body := if tys.isEmpty then lit (short ci.name)
    else seqs ([lit ("(" ++ short ci.name)] ++ (tys.zip xs).flatMap (fun (t, x) => [lit " ", put t x]) ++ [lit ")"])
  s!"\n  | {pat} => {body}"

private def ctorGet (ci : ConstructorVal) (get : Expr → String) : String :=
  let tys := fieldTys ci
  let xs := (List.range tys.length).map (s!"x{·}")
  let pat := s!"@{spelt ci.name}" ++ String.join (xs.map (" " ++ ·))
  if tys.isEmpty then s!"\n  | false, {(short ci.name).quote} => pure ({pat})"
  else s!"\n  | true, {(short ci.name).quote} => do " ++ String.join ((tys.zip xs).map fun (t, x) => s!"let {x} ← {get t}; ") ++ s!"Gear.Text.close; pure ({pat})"

private def genStruct (n : Name) : CommandElabM (Array String) := do
  let env ← getEnv
  let tn := spelt n
  let fs := (getStructureFieldsFlattened env n (includeSubobjectFields := false)).toList
  let dflt (f : Name) := (getEffectiveDefaultFnForField? env n f).isSome
  let fld (f : Name) := f.toString (escape := true)
  let reqs := fs.filter (!dflt ·)
  let opts := fs.filter dflt
  let baseOf (v : Name → String) := s!"let base : {tn} := \{ {", ".intercalate (reqs.map fun f => s!"{fld f} := {v f}")} }; "
  let entry (f : Name) := if dflt f then s!"Gear.Text.opt {(fld f).quote} (Gear.Text.text x.{fld f}) (Gear.Text.text base.{fld f})"
    else s!"Gear.Text.req {(fld f).quote} (Gear.Text.text x.{fld f})"
  let put := s!"def _root_.{tn}.textPut (x : {tn}) : String → String :=\n  {if opts.isEmpty then "" else baseOf (s!"x.{fld ·}")}Gear.Text.fields [{", ".intercalate (fs.map entry)}]"
  let k := fs.length
  let flag (i : Nat) := if i + 1 == k then "_" else s!"f{i + 1}"
  let steps := fs.zipIdx.map fun (f, i) =>
    s!"let (x{i}, {flag i}) ← Gear.Text.{if dflt f then "fieldOpt" else "fieldReq"} {if i == 0 then "true" else s!"f{i}"} {(fld f).quote} (Gear.Text.Text.get n); "
  let xOf (f : Name) := s!"x{fs.idxOf f}"
  let build := if opts.isEmpty then s!"pure \{ {", ".intercalate (reqs.map fun f => s!"{fld f} := {xOf f}")} }"
    else baseOf xOf ++ s!"pure \{ base with {", ".intercalate (opts.map fun f => s!"{fld f} := {xOf f}.getD base.{fld f}")} }"
  let get := s!"def _root_.{tn}.textGet ({if k == 0 then "_" else "n"} : Nat) : Gear.Text.Dec {tn} := do\n  Gear.Text.sym \"\{\"; {String.join steps}Gear.Text.sym \"}\"; {build}"
  return #[put, get, s!"instance : Gear.Text.Text {tn} := ⟨{tn}.textPut, {tn}.textGet⟩"]

private def gen (n : Name) : CommandElabM (Array String) := do
  let env ← getEnv
  if isStructure env n then return ← genStruct n
  let some (.inductInfo iv) := env.find? n | throwError "derive_text: {n} is not an inductive type"
  unless iv.numParams == 0 && iv.numIndices == 0 do throwError "derive_text: {n} has parameters or indices"
  let tn := spelt n
  let mut putAlts := ""
  let mut getAlts := ""
  let mut leaf := false
  for c in iv.ctors do
    let some (.ctorInfo ci) := env.find? c | throwError "derive_text: {c} is not a constructor"
    unless (fieldTys ci).isEmpty do leaf := true
    putAlts := putAlts ++ ctorPut ci fun _ x => s!"(Gear.Text.Text.put {x})"
    getAlts := getAlts ++ ctorGet ci fun _ => "(Gear.Text.Text.get n)"
  return #[s!"def _root_.{tn}.textPut : {tn} → String → String{putAlts}",
    s!"def _root_.{tn}.textGet ({if leaf then "n" else "_"} : Nat) : Gear.Text.Dec {tn} := do\n  let (p, c) ← Gear.Text.head\n  match p, c with{getAlts}\n  | _, _ => Gear.Text.Dec.fail {s!"a constructor of {short n}".quote}",
    s!"instance : Gear.Text.Text {tn} := ⟨{tn}.textPut, {tn}.textGet⟩"]

private partial def putOf (blk : Array Name) (aux : Array Expr) (auxN : Nat → String) (e : Expr) (v : String) : String :=
  let e := e.cleanupAnnotations
  if e.isConst && blk.contains e.constName then s!"({spelt e.constName}.textPut {v})"
  else if !mentions blk e then s!"(Gear.Text.Text.put {v})"
  else s!"({auxN (aux.idxOf e)} {v})"

private partial def getOf (blk : Array Name) (recN : Nat → String) (e : Expr) : String :=
  let e := e.cleanupAnnotations
  if e.isConst && blk.contains e.constName then recN (blk.idxOf e.constName)
  else if !mentions blk e then "(Gear.Text.Text.get n)"
  else
    let args := e.getAppArgs.map (getOf blk recN)
    if e.isAppOfArity ``List 1 then s!"(Gear.Text.getList {args[0]!})"
    else if e.isAppOfArity ``Array 1 then s!"(Gear.Text.getArray {args[0]!})"
    else if e.isAppOfArity ``Option 1 then s!"(Gear.Text.getOption {args[0]!})"
    else s!"(Gear.Text.getPair {args[0]!} {args[1]!})"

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
    if isStructure env n then throwError "derive_text: {n} is a structure in a recursive block"
    let some (.inductInfo iv) := env.find? n | throwError "derive_text: {n} is not an inductive type"
    unless iv.numParams == 0 && iv.numIndices == 0 do throwError "derive_text: {n} has parameters or indices"
    unless iv.ctors.length > 0 do throwError "derive_text: {n} has no constructors"
    let mut cs := #[]
    for c in iv.ctors do
      let some (.ctorInfo ci) := env.find? c | throwError "derive_text: {c} is not a constructor"
      cs := cs.push ci
    ivs := ivs.push (n, cs)
  let mut aux : Array Expr := #[]
  for (n, cs) in ivs do
    for ci in cs do
      for d in fieldTys ci do
        match nest blk n aux d with
        | .ok a => aux := a
        | .error e => throwError "derive_text: {e}"
  let head := spelt blk[0]!
  let auxN := fun (i : Nat) => s!"{head}.textPutNest{i}"
  let restN := fun (i : Nat) => s!"{head}.textPutRest{i}"
  let k := blk.size
  let recN := fun (j : Nat) => if k == 1 then "rec" else s!"rec{j}"
  let mut puts := #[]
  for (n, cs) in ivs do
    let tn := spelt n
    let alts := String.join (cs.toList.map fun ci => ctorPut ci (putOf blk aux auxN))
    puts := puts.push s!"def _root_.{tn}.textPut : {tn} → String → String{alts}\ntermination_by structural x => x"
  for (e, i) in aux.zipIdx do
    let sig ← match spell e with
      | .ok s => pure s
      | .error s => throwError "derive_text: cannot spell the type {s} nested in {blk[0]!}"
    let args := e.getAppArgs
    if e.isAppOfArity ``List 1 then
      let y := putOf blk aux auxN args[0]! "y"
      puts := puts.push s!"def _root_.{auxN i} : {sig} → String → String\n  | [] => {lit "[]"}\n  | y :: ys => {seqs [lit "[", y, s!"({restN i} ys)", lit "]"]}\ntermination_by structural x => x"
      puts := puts.push s!"def _root_.{restN i} : {sig} → String → String\n  | [] => fun s => s\n  | y :: ys => {seqs [lit ", ", y, s!"({restN i} ys)"]}\ntermination_by structural x => x"
    else if e.isAppOfArity ``Array 1 then
      let l := aux.idxOf (mkApp (.const ``List e.getAppFn.constLevels!) args[0]!)
      puts := puts.push s!"def _root_.{auxN i} : {sig} → String → String\n  | ⟨ys⟩ => {seqs [lit "#", s!"({auxN l} ys)"]}\ntermination_by structural x => x"
    else if e.isAppOfArity ``Option 1 then
      puts := puts.push s!"def _root_.{auxN i} : {sig} → String → String\n  | none => {lit "none"}\n  | some y => {seqs [lit "(some ", putOf blk aux auxN args[0]! "y", lit ")"]}\ntermination_by structural x => x"
    else
      puts := puts.push s!"def _root_.{auxN i} : {sig} → String → String\n  | (y, z) => {seqs [lit "(", putOf blk aux auxN args[0]! "y", lit ", ", putOf blk aux auxN args[1]! "z", lit ")"]}\ntermination_by structural x => x"
  let putCmd := if puts.size == 1 then puts[0]! else "mutual\n" ++ "\n".intercalate puts.toList ++ "\nend"
  let mut ks := #[]
  let mut gets := #[]
  let mut insts := #[]
  for (n, cs) in ivs do
    let tn := spelt n
    let used := cs.foldl (fun acc ci => (fieldTys ci).foldl (fun acc t => acc ++ recsUsed blk t) acc) #[]
    let leaf := cs.any fun ci => (fieldTys ci).any (leafy blk)
    let recs := String.join <| (List.range k).map fun j =>
      s!" ({if used.contains j then recN j else "_"} : Gear.Text.Dec {spelt blk[j]!})"
    let alts := String.join (cs.toList.map fun ci => ctorGet ci (getOf blk recN))
    ks := ks.push s!"@[inline] def _root_.{tn}.textGetK{recs} ({if leaf then "n" else "_"} : Nat) : Gear.Text.Dec {tn} := do\n  let (p, c) ← Gear.Text.head\n  match p, c with{alts}\n  | _, _ => Gear.Text.Dec.fail {s!"a constructor of {short n}".quote}"
    let call := s!"{tn}.textGetK" ++ String.join ((List.range k).map fun j => s!" ({spelt blk[j]!}.textGet n)") ++ " n"
    gets := gets.push s!"def _root_.{tn}.textGet : Nat → Gear.Text.Dec {tn}\n  | 0 => Gear.Text.Dec.fail \"less nesting\"\n  | n + 1 => {call}\ntermination_by structural n => n"
    insts := insts.push s!"instance : Gear.Text.Text {tn} := ⟨{tn}.textPut, {tn}.textGet⟩"
  let getCmd := if gets.size == 1 then gets[0]! else "mutual\n" ++ "\n".intercalate gets.toList ++ "\nend"
  return #[putCmd] ++ ks ++ #[getCmd] ++ insts

private def withInfo (i : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node i k (args.map (withInfo i))
  | .atom _ v => .atom i v
  | .ident _ raw v pre => .ident i raw v pre
  | .missing => .missing

elab "derive_text " ids:ident+ : command => do
  let mut done : NameSet := {}
  for id in ids do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    if done.contains n then continue
    let some (.inductInfo iv) := (← getEnv).find? n | throwError "derive_text: {n} is not an inductive type"
    let block := iv.all.length > 1 || iv.isRec || iv.isNested
    if block then done := iv.all.foldl NameSet.insert done
    for s in ← if block then genBlock iv.all.toArray else gen n do
      match Parser.runParserCategory (← getEnv) `command s with
      | .ok stx => elabCommand (withInfo (SourceInfo.fromRef id) stx)
      | .error e => throwError "derive_text: {n}: {e}\n{s}"

end Gear.Text.Derive
