module

public import Hpl.Front.IR.Decl
public import Hpl.Front.LcnfWalk
import Hpl.Front.Import.Clone
import Hpl.Front.Spec.Key
import Hpl.Front.TotalNs
import Gear.Dedup
open Gear (dedup)

public section

namespace Hpl.CSimpLogical

open Lean Compiler LCNF

structure Entry where
  f : Name
  g : Name
  loops : Array Name
  deriving Inhabited, Repr

private def codeOf (d : LCNF.Decl .pure) : Option (LCNF.Code .pure) := match d.value with | .code c => some c | _ => none

private def isListTy (e : Lean.Expr) : Bool := e.isAppOf ``List

private def isFnTy (e : Lean.Expr) : Bool := e.isForall

structure Facts where
  decl : Name → Option (LCNF.Decl .pure)
  ctor : Name → Bool
  matcher : Name → Bool
  implementedBy : Name → Bool
  extern : Name → Bool
  recursor : Name → Bool

private def unwrap (facts : Facts) (d : LCNF.Decl .pure) (map : Array (Option Nat)) (fuel : Nat := 4) : LCNF.Decl .pure × Array (Option Nat) × List Name := Id.run do
  if fuel == 0 then return (d, map, [])
  let some code := codeOf d | return (d, map, [])
  let pIdx (x : FVarId) : Option Nat := d.params.findIdx? (·.fvarId == x)
  let noParam (a : LCNF.Arg .pure) : Bool := match a with | .fvar x => (pIdx x).isNone | _ => true
  let last := Lcnf.walkP (ρ := Unit) (γ := Option (Name × Array (LCNF.Arg .pure))) (fun _ _ fc => match fc with
    | .let x (.return r, _) => if r == x.fvarId then (match x.value with | .const n _ args _ => some (n, args) | _ => none) else none
    | .let x (_, k) => match x.value with
      | .const _ _ args _ => if args.all noParam then k () else none
      | .lit .. | .erased => k ()
      | _ => none
    | _ => none) ()
  let some (g, args) := last code | return (d, map, [])
  if g == d.name then return (d, map, [])
  let some gd := facts.decl g | return (d, map, [])
  if gd.params.size != args.size then return (d, map, [])
  let m' := args.map fun a => match a with | .fvar x => (pIdx x).bind (map[·]?.join) | _ => none
  let (e, m, path) := unwrap facts gd m' (fuel - 1)
  return (e, m, g :: path)
termination_by fuel

private inductive V where
  | nil | param (i : Nat) | tail (i : Nat) | self (tailCall : Bool) | cons (t : V) | toList | rev | callee | other
  deriving Inhabited, BEq

private structure Ctx where
  self : Name
  ps : Array (LCNF.Param .pure)
  vars : Std.HashMap FVarId V := {}
  nilP : List Nat := []

private def Ctx.pIdx (c : Ctx) (x : FVarId) : Option Nat := c.ps.findIdx? (·.fvarId == x)

private def Ctx.argV (c : Ctx) : LCNF.Arg .pure → V
  | .fvar x => match c.pIdx x with | some i => .param i | none => c.vars.getD x .other
  | _ => .other

private def Ctx.valOf (c : Ctx) : LCNF.LetValue .pure → V
  | .const n _ args _ =>
    if n == ``List.nil then .nil
    else if n == ``List.cons then (match args[2]? with | some a => .cons (c.argV a) | none => .other)
    else if n == c.self then .self false
    else if n == ``Array.toList || n == ``Array.toListImpl then .toList
    else if Prim.base n == ``List.reverse then .rev
    else .callee
  | .fvar x _ => c.vars.getD x .other
  | _ => .other

private def ends (c : Ctx) (code : LCNF.Code .pure) : List String :=
  Lcnf.walkP (fun c _ fc => match fc with
    | .let d (k0, k) =>
      let v := c.valOf d.value
      let v := match v, k0 with
        | .self _, .return r => if r == d.fvarId then .self true else v
        | _, _ => v
      k { c with vars := c.vars.insert d.fvarId v }
    | .fun _ _ (_, k) => "closure" :: k c
    | .jp _ (_, b) (_, k) => b c ++ k c
    | .jmp _ _ => ["jump"]
    | .unreach _ => ["unreach"]
    | .cases cs alts =>
      let pi := c.pIdx cs.discr
      alts.toList.flatMap fun (a, _, k) => match a with
        | .alt ctor params _ _ =>
          let c' := if ctor == ``List.cons then
              match pi, params[1]? with
                | some i, some t => { c with vars := c.vars.insert t.fvarId (.tail i) }
                | _, _ => c
            else if ctor == ``List.nil then match pi with
              | some i => { c with nilP := i :: c.nilP } | none => c
            else c
          k c'
        | .default _ => k c
    | .ret r =>
      let v := match c.pIdx r with | some i => V.param i | none => c.vars.getD r .other
      [match v with
        | .self true => "skip"
        | .nil | .param _ | .tail _ => "end"
        | .cons (.self _) | .cons (.cons (.self _)) => "emit"
        | .cons .nil | .cons (.param _) | .cons (.tail _) => "end"
        | .toList | .rev => "acc"
        | _ => "other"]) c code

private def hasSelf (n : Name) (c : LCNF.Code .pure) : Bool :=
  Lcnf.any (fun c => match c with
    | .let d _ => match d.value with | .const m .. => m == n | _ => false
    | _ => false) c

private def emitterForm (d : LCNF.Decl .pure) (code : LCNF.Code .pure) : String := Id.run do
  unless isListTy d.type.getForallBody do return "-"
  let es := dedup (ends { self := d.name, ps := d.params } code)
  if !hasSelf d.name code then return "nonrec"
  if es.contains "emit" && es.all (fun e => e == "emit" || e == "end" || e == "skip" || e == "unreach") then return "guarded"
  if es.all (fun e => e == "skip" || e == "end" || e == "unreach") then return "backward"
  if es.contains "acc" && es.all (fun e => e == "skip" || e == "acc" || e == "unreach") then return "accumulator"
  return "no"

private def listCalls (c : LCNF.Code .pure) : Nat :=
  Lcnf.fold (fun n c => match c with
    | .let d _ => n + (if !isListTy d.type then 0 else match d.value with
      | .const _ _ args _ => if args.any (· matches .fvar _) then 1 else 0 | .fvar .. => 1 | _ => 0)
    | _ => n) 0 c

private def retCallee (code : LCNF.Code .pure) : Option Name :=
  if listCalls code != 1 then none else go {} code
where
  go (m : Std.HashMap FVarId Name) (c : LCNF.Code .pure) : Option Name :=
    Lcnf.walk (fun m _ fc => match fc with
      | .let d k => k (match d.value with | .const n .. => m.insert d.fvarId n | _ => m)
      | .ret r => m[r]?
      | .fun .. | .jp .. | .jmp .. | .cases .. | .unreach _ => none) m c

private def replForm (facts : Facts) (g : Name) : Option String := Id.run do
  let some d := facts.decl g | return none
  let (e, _, _) := unwrap facts d (d.params.mapIdx fun i _ => some i)
  let some code := codeOf e | return none
  let em := emitterForm e code
  if em == "nonrec" then
    if let some n := retCallee code then
      if let some gd := facts.decl n then
        if let some gc := codeOf gd then return some (emitterForm gd gc)
  return some em

private def stepLet (facts : Facts) (fnPs : Std.HashSet FVarId) : LCNF.LetValue .pure → Bool
  | .lit _ | .erased | .proj .. => true
  | .const n _ _ _ => facts.ctor n || Fuse.inTotalNs n
  | .fvar x _ => fnPs.contains x
  | _ => false

private structure GCtx where
  self : Name
  ps : Array (LCNF.Param .pure)
  fnPs : Std.HashSet FVarId
  tails : Std.HashMap FVarId Nat := {}
  steps : Std.HashMap FVarId Nat := {}
  lits : Std.HashSet FVarId := {}
  selfCalls : Nat := 0

private def guardedWhy (facts : Facts) (c : GCtx) (code : LCNF.Code .pure) : Option String :=
  Lcnf.walk (fun c _ fc => match fc with
    | .let d k =>
      match d.value with
      | .const n _ args _ =>
        if n == c.self then
          if c.selfCalls ≥ 1 then some "a path makes two self calls"
          else if args.size != c.ps.size then some "a self call with another arity"
          else
            let okArg (i : Nat) (a : LCNF.Arg .pure) : Option Bool := match a with
              | .erased | .type .. => some false
              | .fvar x =>
                if c.ps[i]?.any (·.fvarId == x) then some false
                else if c.tails[x]? == some i || c.steps[x]? == some i then some true
                else none
            let rs := args.mapIdx okArg
            if rs.any (·.isNone) then some "a self call's argument is no parameter, tail of its matched list or counter stepped by a constant"
            else if !rs.any (· == some true) then some "a self call on the same arguments"
            else k { c with selfCalls := c.selfCalls + 1 }
        else if !stepLet facts c.fnPs d.value then some s!"a step calls {n}, not O(1) and total by shape"
        else
          let step := match args.toList with
            | [.fvar p, .fvar l] => if c.lits.contains l then c.ps.findIdx? (·.fvarId == p) else none
            | _ => none
          let c := match step with
            | some i => if Prim.numOp? .nat n matches some .sub | some .add then { c with steps := c.steps.insert d.fvarId i } else c
            | none => c
          k c
      | .lit _ => k { c with lits := c.lits.insert d.fvarId }
      | v => if stepLet facts c.fnPs v then k c else some "a step applies a value that is no function parameter"
    | .fun .. => some "a step makes a closure"
    | .jp .. | .jmp .. => some "a join point"
    | .cases cs alts =>
      let pi := c.ps.findIdx? (·.fvarId == cs.discr)
      alts.toList.foldl (init := none) fun acc (a, k) => acc.orElse fun _ => match a with
        | .alt ctor params _ _ =>
          let c' := if ctor == ``List.cons then
              match pi, params[1]? with
              | some i, some t => { c with tails := c.tails.insert t.fvarId i }
              | _, _ => c
            else if ctor == ``Nat.succ then
              match pi, params[0]? with
              | some i, some t => { c with steps := c.steps.insert t.fvarId i }
              | _, _ => c
            else c
          k c'
        | .default _ => k c
    | .ret _ | .unreach _ => none) c code

private def combines (self : Name) (sr : Std.HashSet FVarId) (c : LCNF.Code .pure) : Bool :=
  Lcnf.walk (fun sr _ fc => match fc with
    | .let d k =>
      let isSelf := match d.value with | .const n .. => n == self | _ => false
      let argIs (a : LCNF.Arg .pure) : Bool := match a with | .fvar x => sr.contains x | _ => false
      let bad := match d.value with
        | .const n _ args _ => if n == ``List.cons then (args.pop.any argIs) else args.any argIs
        | .fvar f args => sr.contains f || args.any argIs
        | .proj _ _ x _ => sr.contains x
        | _ => false
      bad || k (if isSelf then sr.insert d.fvarId else sr)
    | .fun _ b k | .jp _ b k => b sr || k sr
    | .cases cs alts => sr.contains cs.discr || alts.any (·.2 sr)
    | .jmp _ args => args.any fun a => match a with | .fvar x => sr.contains x | _ => false
    | .ret _ | .unreach _ => false) sr c

private def usesFn (fnVars : Std.HashSet FVarId) : LCNF.LetValue .pure → Bool
  | .const _ _ args _ => args.any fun a => match a with | .fvar x => fnVars.contains x | _ => false
  | .fvar f args => fnVars.contains f || args.any fun a => match a with | .fvar x => fnVars.contains x | _ => false
  | .proj _ _ x _ => fnVars.contains x
  | _ => false

private def restOk (fnVars : Std.HashSet FVarId) (self : Name) (ps : Array (LCNF.Param .pure)) (tl : FVarId) (wi : Nat) (c : LCNF.Code .pure)
    (needStep := true) : Bool :=
  go c
where
  go (c : LCNF.Code .pure) : Bool :=
    Lcnf.walk (ρ := Unit) (fun _ _ fc => match fc with
      | .let l k =>
        let ok := match l.value with
          | .const n _ args _ =>
            if n == self then
              args.size == ps.size &&
              (List.range args.size).all (fun i => match args[i]! with
                | .fvar x => if fnVars.contains x then ps[i]!.fvarId == x else true
                | _ => true) &&
              (!needStep || args[wi]? == some (.fvar tl))
            else !usesFn fnVars l.value
          | v => !usesFn fnVars v
        ok && k ()
      | .fun _ b k | .jp _ b k => b () && k ()
      | .cases cs alts => !fnVars.contains cs.discr && alts.all (·.2 ())
      | .jmp _ args => !args.any fun a => match a with | .fvar x => fnVars.contains x | _ => false
      | .ret r => !fnVars.contains r
      | .unreach _ => true) () c


private def continues (self : Name) (c : LCNF.Code .pure) : Option Bool :=
  if !hasSelf self c then some false else go c
where
  go (c : LCNF.Code .pure) : Option Bool :=
    Lcnf.walk (ρ := Unit) (fun _ _ fc => match fc with
      | .let d k => if (match d.value with | .const n .. => n == self | _ => false) then some true else k ()
      | .cases _ alts =>
        let rs := alts.toList.map (·.2 ())
        if rs.all (· == some true) then some true else if rs.all (· == some false) then some false else none
      | .fun _ _ k | .jp _ _ k => k ()
      | .jmp .. | .ret _ | .unreach _ => some false) () c

private def applications (d : LCNF.Decl .pure) (map : Array (Option Nat)) : Except String (Option Nat × List Nat × List Name) := do
  let some code := codeOf d | throw "no body"
  let fnIdx := (List.range d.params.size).filter fun i => d.params[i]!.type |> isFnTy
  if fnIdx.isEmpty then return (none, [], [])
  let fnVars : Std.HashSet FVarId := fnIdx.foldl (fun s i => s.insert d.params[i]!.fvarId) {}
  let pIdx (x : FVarId) : Option Nat := d.params.findIdx? (·.fvarId == x)
  let (pre, rest) := peel code
  unless pre.all (fun l => !usesFn fnVars l.value) do throw "a function parameter is used before the walk's test"
  let .cases cs := rest | throw "the loop does not start by matching a list parameter"
  let some wi := pIdx cs.discr | throw "the loop does not start by matching a list parameter"
  let some top := map[wi]?.join | throw "the walked list is no parameter of the function"
  let mut applied : List Nat := []
  let mut cont : List Name := []
  for alt in cs.alts do
    match alt with
    | .alt ctor params body _ =>
      if ctor == ``List.cons then
        let some hd := params[0]? | throw "a cons with no head"
        let some tl := params[1]? | throw "a cons with no tail"
        let (pre, k) := peel body
        let mut app : Option (Nat × FVarId) := none
        for l in pre do
          match l.value with
          | .fvar f args =>
            if let some i := pIdx f then
              if fnVars.contains f then
                if app.isSome then throw "two applications of a function parameter in one step"
                unless args.any (· == .fvar hd.fvarId) do throw "a function parameter is applied to something other than the head"
                unless args.all (fun a => match a with | .fvar x => x == hd.fvarId || (pIdx x).isSome && !fnVars.contains x | _ => true) do
                  throw "a function parameter is applied to a value the step computed"
                app := some (i, l.fvarId)
            else if args.any (fun a => match a with | .fvar x => fnVars.contains x | _ => false) then throw "a function parameter is passed to a closure"
          | v => if usesFn fnVars v then throw "a function parameter is used in a step other than by an application"
        unless restOk fnVars d.name d.params tl.fvarId wi k do
          throw "a function parameter is used after the walk's test, or the self call does not step the walked list by one cell"
        if let some (i, r) := app then
          let .cases t := k | throw "the application's result is not the step's first test"
          unless t.discr == r do throw "the application's result is not the step's first test"
          for a in t.alts do
            match a, continues d.name a.getCode with
            | .alt c _ _ _, some true => cont := c :: cont
            | .alt .., some false => pure ()
            | .default _, _ => throw "the step's test has a default alternative"
            | _, none => throw "an alternative of the step's test continues on some paths only"
          applied := [i]
      else
        unless restOk fnVars d.name d.params (FVarId.mk .anonymous) wi body (needStep := false) do
          throw "a function parameter is used outside the walk's cons branch"
    | .default body =>
      unless restOk fnVars d.name d.params (FVarId.mk .anonymous) wi body (needStep := false) do
        throw "a function parameter is used outside the walk's cons branch"
  let topApplied := applied.filterMap (map[·]?.join)
  if topApplied.length != applied.length then throw "an applied function is no parameter of the function"
  return (some top, topApplied, cont.mergeSort (·.toString ≤ ·.toString))
where
  peel (c : LCNF.Code .pure) : List (LCNF.LetDecl .pure) × LCNF.Code .pure :=
    Lcnf.walk (ρ := Unit) (fun _ c fc => match fc with
      | .let l k => let (ls, r) := k (); (l :: ls, r)
      | _ => ([], c)) () c

def check (facts : Facts) (f g : Name) : Except String Entry := do
  let some fd := facts.decl f | throw "f has no LCNF (condition 1)"
  let top := fd.params.mapIdx fun i _ => some i
  let (fl, fmap, path) := unwrap facts fd top
  let some fcode := codeOf fl | throw "f has no body (condition 1)"
  unless isListTy fl.type.getForallBody do throw "f gives no list"
  unless emitterForm fl fcode == "guarded" do throw "f is not a guarded emitter (condition 2)"
  let fnPs : Std.HashSet FVarId := fl.params.foldl (fun s p => if isFnTy p.type then s.insert p.fvarId else s) {}
  if let some why := guardedWhy facts { self := fl.name, ps := fl.params, fnPs } fcode then throw s!"{why} (condition 2)"
  if combines fl.name {} fcode then throw "f is a right consumer (condition 5)"
  match replForm facts g with
  | none => throw "g has no LCNF"
  | some form =>
    if ["guarded", "accumulator", "backward"].contains form then throw s!"g is an emitter ({form}): it fuses as it is (condition 3)"
  let anyFn := fd.params.any (isFnTy ·.type)
  if anyFn then
    let some gd := facts.decl g | throw "g has no LCNF"
    let (gl, gmap, _) := unwrap facts gd (gd.params.mapIdx fun i _ => some i)
    match applications fl fmap, applications gl gmap with
    | .error e, _ => throw s!"f: {e} (condition 4)"
    | _, .error e => throw s!"g: {e} (condition 4)"
    | .ok (fw, fa, fc), .ok (gw, ga, gc) =>
      unless fw == gw do throw "f and g walk different lists (condition 4)"
      unless fa == ga do throw "f and g apply different parameters (condition 4)"
      unless fc == gc do throw "f and g go on after different results of the parameter (condition 4)"
  return { f, g, loops := (dedup ((#[f] ++ path.toArray).push fl.name).toList).toArray }

private def constsOf (c : LCNF.Code .pure) (s : Std.HashSet Name) : Std.HashSet Name :=
  Lcnf.fold (fun s c => match c with
    | .let d _ => match d.value with | .const n .. => s.insert n | _ => s
    | _ => s) s c

def logicalName (f : Name) : Name := .str f "_hpl_logical"

private def dropLogical : Name → Name
  | .str p s => if s == "_hpl_logical" then dropLogical p else .str (dropLogical p) s
  | .num p k => .num (dropLogical p) k
  | .anonymous => .anonymous

private def renameVal : LCNF.LetValue pu → LCNF.LetValue pu
  | .const n us args h => .const (dropLogical n) us args h
  | .fap f args h => .fap (dropLogical f) args h
  | .pap f args h => .pap (dropLogical f) args h
  | v => v

mutual
private def renameCode : LCNF.Code pu → LCNF.Code pu
  | .let d k => .let { d with value := renameVal d.value } (renameCode k)
  | .fun d k h => .fun (renameFun d) (renameCode k) h
  | .jp d k => .jp (renameFun d) (renameCode k)
  | .cases (.mk tn rt x ⟨alts⟩) => .cases (.mk tn rt x ⟨renameAlts alts⟩)
  | .oset x i y k h => .oset x i y (renameCode k) h
  | .uset x i y k h => .uset x i y (renameCode k) h
  | .sset x i o y t k h => .sset x i o y t (renameCode k) h
  | .setTag x c k h => .setTag x c (renameCode k) h
  | .inc x n c p k h => .inc x n c p (renameCode k) h
  | .dec x n c p o k h => .dec x n c p o (renameCode k) h
  | .del x k h => .del x (renameCode k) h
  | c@(.jmp ..) | c@(.return _) | c@(.unreach _) => c
private def renameFun : LCNF.FunDecl pu → LCNF.FunDecl pu
  | .mk fv bn ps ty v => .mk fv bn ps ty (renameCode v)
private def renameAlts : List (LCNF.Alt pu) → List (LCNF.Alt pu)
  | [] => []
  | .alt c ps k h :: as => .alt c ps (renameCode k) h :: renameAlts as
  | .ctorAlt i k h :: as => .ctorAlt i (renameCode k) h :: renameAlts as
  | .default k :: as => .default (renameCode k) :: renameAlts as
end

private def renameDecl (n : Name) (d : LCNF.Decl pu) : LCNF.Decl pu :=
  { d with name := n, value := d.value.mapCode renameCode }

inductive Change where
  | same
  | rewrite (mono : Option (LCNF.Decl .pure)) (imp : LCNF.Decl .impure)
  | library (mono : Option (LCNF.Decl .pure)) (sig : LCNF.Signature .impure)

def relabel (mono : Option (LCNF.Decl .pure)) (imp : LCNF.Decl .impure) : Change :=
  let n := dropLogical imp.name
  let mono' := mono.map (renameDecl n)
  let imp' := renameDecl n imp
  if n != imp.name then .library mono' imp'.toSignature
  else if (mono'.map (·.value)) == (mono.map (·.value)) && imp'.value == imp.value then .same
  else .rewrite mono' imp'

structure Lowered where
  fn : Name
  copy : Name
  made : Array Name
  uses : Array Name
  deriving Inhabited

private def mentions (fs : Std.HashSet Name) (e : Lean.Expr) : Bool :=
  (e.find? fun | .const n _ => fs.contains n | _ => false).isSome

private def recursive (facts : Facts) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const n _ => facts.recursor n ||
        n == ``WellFounded.fix || n == ``WellFounded.fixF
    | _ => false).isSome

def candidates (facts : Facts) (pref : Array Entry) (defs : List DefinitionVal) : Array DefinitionVal := Id.run do
  let fs : Std.HashSet Name := pref.foldl (fun s e => s.insert e.f) {}
  let mut out := #[]
  for d in defs do
    let n := d.name
    unless d.safety == .safe do continue
    if facts.matcher n || facts.implementedBy n || facts.extern n then continue
    unless mentions fs d.value do continue
    if recursive facts d.value then continue
    let some md := facts.decl n | continue
    unless md.value matches .code _ do continue
    out := out.push d
  return out.qsort (·.name.toString < ·.name.toString)

private def copyOf (l n : Name) : Bool :=
  n == l || specOf l n || match n with
    | .str p s => (s == "_hpl_lib" || s == "_hpl_r" || s.startsWith "_hpl_cp" || s == Prim.redArgTag || SpecInst.isTag s) && copyOf l p
    | .num p _ => copyOf l p
    | .anonymous => false
where
  specOf (l n : Name) : Bool := match n with
    | .str _ s => Prim.isSpecTag s && Prim.specIn l n
    | _ => false

private def copyName (contains : Name → Bool) (n : Name) : Name := Id.run do
  let mut c := n ++ `_hpl_csimp
  for i in [1:1000] do
    if !contains c then break
    c := n ++ Name.mkSimple s!"_hpl_csimp{i}"
  return c

def copyDef (contains : Name → Bool) (pref : Array Entry) (d : DefinitionVal) : DefinitionVal :=
  let copy := copyName contains d.name
  let value := d.value.replace fun
    | .const n us => if pref.any (·.f == n) && contains (logicalName n) then some (.const (logicalName n) us) else none
    | _ => none
  { d with name := copy, all := [copy], value }

def lowered? (facts : Facts) (pref : Array Entry) (fn copy : Name) (made : Array Name) : Option Lowered := do
  guard (made.contains copy)
  let mut called : Std.HashSet Name := {}
  for m in made do
    if let some md := facts.decl m then
      if let .code c := md.value then called := constsOf c called
  let uses := pref.filter (fun e => e.loops.any fun l => called.any (copyOf l ·)) |>.map (·.f)
  guard (!uses.isEmpty)
  return { fn, copy, made := made.qsort (·.toString < ·.toString), uses }

def ownerOf (owner : Std.HashMap Name Name) (n : Name) : Option Name :=
  match owner[n]? with
  | some h => some h
  | none => match n with
    | .str p _ | .num p _ => ownerOf owner p
    | .anonymous => none

def unfused (p : Program) (loops : Array Name) (owner : Std.HashMap Name Name) : Array (Option Name × Name × Name) := Id.run do
  let isLoop (n : Name) : Bool := loops.any (copyOf · n)
  let mut out := #[]
  for d in p.decls do
    if isLoop d.name then continue
    for c in d.body.callees ++ Import.prims d.body do
      if isLoop c then
        out := out.push (ownerOf owner d.name, d.name, c)
  return out

end Hpl.CSimpLogical
