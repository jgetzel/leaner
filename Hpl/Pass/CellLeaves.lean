module

public import Hpl.Pass.PassM
import Hpl.Front.CodeKit
import Hpl.Front.IRUtil

public section

namespace Hpl.CellLeaves

open Std

abbrev M := StateT Var (Except String)

structure Cx where
  fn : Lean.Name
  adts : HashMap Ty.Key AdtInfo
  datas : Ty.Datas
  tls : HashMap Var Place.TL

def fresh : M Var := modifyGet fun n => (n, n + 1)

def fail {α : Type} (cx : Cx) (why : String) : M α := throw s!"leaner: internal: {cx.fn}: {why} (report this)"

def keyAt (cx : Cx) (t : Ty) (key : Ty.Lean) : List Nat → M Ty.Lean
  | [] => pure key
  | i :: p => do
    let .struct _ r := t | fail cx s!"field {i} of a {t.show}"
    let some k := cx.datas.valueField? cx.adts t key r.cidx i | fail cx s!"no Lean type for field {i} of {t.show}"
    let some u := t.at? [i] | fail cx s!"no field {i} in {t.show}"
    keyAt cx u k p

def splitAt (s : Slot) (r : Rec) : Option Rec.Field := r.placed.find? fun f => f.ours == s && !f.leaves.isEmpty

def splitField (cx : Cx) (n : Ty.Key) (c : Option Nat) (s : Slot) : M (Option Rec.Field) := do
  let some a := cx.adts[n]? | return none
  match c with
  | some i => return (a.ctors.find? (·.cidx == i)).bind (splitAt s)
  | none => match a.ctors.filterMap (splitAt s) with
    | [] => return none
    | f :: fs => if fs.all (· == f) then return some f else fail cx s!"a projection of {repr s} outside a cases on its constructor"

def operands (cx : Cx) (vars : HashMap (List Nat) Var) (p : List Nat) (pt : Ty) : M (List Operand) :=
  (List.range pt.fieldCount).mapM fun i => match vars[p ++ [i]]? with
    | some v => pure (Operand.of v)
    | none => fail cx s!"no value for field {p ++ [i]} of {pt.show}"

def proj (cx : Cx) (x : Var) (t : Place.TL) (ct : Bool) (y : Operand) (f : Rec.Field) (k : Code) : M Code := do
  let mut vars : HashMap (List Nat) Var := {}
  let mut binds : Array (Var × Place.TL × Expr) := #[]
  for l in f.leaves do
    let v ← fresh
    binds := binds.push (v, .stated (← keyAt cx f.ty t.key l.path) l.ty, .proj l.slot y)
    vars := vars.insert l.path v
  for (p, pt) in f.prefixes.reverse do
    unless p.isEmpty do
      let v ← fresh
      binds := binds.push (v, .stated (← keyAt cx f.ty t.key p) pt, .mk (← operands cx vars p pt))
      vars := vars.insert p v
  return Code.wrapPlainArr binds (.let x t ct (.mk (← operands cx vars [] f.ty)) k)

def ctorArgs (cx : Cx) (r : Rec) (fs : List (Slot × Operand)) : M (Array (Var × Place.TL × Expr) × List (Slot × Operand)) := do
  let mut binds : Array (Var × Place.TL × Expr) := #[]
  let mut out : Array (Slot × Operand) := #[]
  for (s, y) in fs do
    match splitAt s r with
    | none => out := out.push (s, y)
    | some f =>
      let some yt := cx.tls[y.var]? | fail cx s!"x_{y.var} has no type"
      let mut vars : HashMap (List Nat) Operand := ({} : HashMap (List Nat) Operand).insert [] y
      for p in (f.prefixes.map (·.1)).filter (!·.isEmpty) ++ f.leaves.map (·.path) do
        let some i := p.getLast? | fail cx "an empty field path"
        let some parent := vars[p.dropLast]? | fail cx s!"no value for field {p.dropLast} of {f.ty.show}"
        let some pt := f.ty.at? p | fail cx s!"no field {p} in {f.ty.show}"
        let v ← fresh
        binds := binds.push (v, .stated (← keyAt cx f.ty yt.key p) pt, .field i parent)
        vars := vars.insert p (Operand.of v)
      for l in f.leaves do
        let some v := vars[l.path]? | fail cx s!"no value for field {l.path} of {f.ty.show}"
        out := out.push (l.slot, v)
  return (binds, out.toList)

def hooks (cx : Cx) : Code.Hooks M (HashMap Var Nat) where
  «let» r x t ct e _ k := do
    let k ← k
    let keep : Code := .let x t ct e k
    match e with
    | .proj s y =>
      let some yt := cx.tls[y.var]? | return keep
      let .adt n := yt.lay | return keep
      match ← splitField cx n r[y.var]? s with
      | some f => proj cx x t ct y f k
      | none => return keep
    | .ctor c s u ss fs =>
      let .adt n := t.lay | return keep
      let some rc := (cx.adts[n]?).bind (·.ctors.find? (·.cidx == c)) | return keep
      if !rc.placed.any (!·.leaves.isEmpty) then return keep
      let (binds, fs') ← ctorArgs cx rc fs
      return Code.wrapPlainArr binds (.let x t ct (.ctor c s u ss fs') k)
    | _ => catchall% pure keep

def scope : Code.Scope (HashMap Var Nat) where
  alt r x tag := r.insert x.var tag
  letK r x _ e := match e with
    | .ctor c .. => r.insert x c
    | _ => catchall% r

def decl (adts : HashMap Ty.Key AdtInfo) (datas : Ty.Datas) (d : Decl) : Except String Decl := do
  let cx : Cx := { fn := d.name, adts, datas, tls := HashMap.ofList (Decl.binders d) }
  let body ← (Code.rewriteM ((hooks cx).toRewrite scope) {} d.body).run' (Decl.firstVar d)
  return { d with body }

def program (p : Program) : Except String Program := do
  unless p.adts.any (·.ctors.any (·.placed.any (!·.leaves.isEmpty))) do return p
  let adts : HashMap Ty.Key AdtInfo := p.adtMap
  return p.withDecls (← p.decls.mapM (decl adts p.datas))

end Hpl.CellLeaves

namespace Hpl.Pipeline.Passes

def withLeaves {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout) : Pass In Out pin pout :=
  { P with
    run := fun prm i p => do
      let (s, o) ← P.run prm i p
      match s with
      | .skip => pure (.skip, o)
      | .out q => match CellLeaves.program q with
        | .ok q => pure (.out q, o)
        | .error e => throw (.msg e) }

end Hpl.Pipeline.Passes
