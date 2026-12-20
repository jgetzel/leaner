module

public import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
import Hpl.Front.IRUtil
import Hpl.Front.Rep
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Unbox.Conv

public section

namespace Hpl.Unbox

open Std

def deepUnboxes (xs : List Var) (c : Code) : List (Var × Ty) := c.collect fun
  | .let _ _ _ e _ => match e with
    | .conv c x => if c.layKind == Conv.Kind.unbox && xs.contains x.var && (c.held matches .arr _ | .adt _) then [(x.var, c.held)] else []
    | _ => []
  | .jp .. | .cases .. | .jmp .. | .ret .. | .unreachable | .inc .. | .dec .. => []

section
set_option linter.unusedSimpArgs false

attribute [irreducible] deepUnboxes

end

def papsIn (c : Code) : List Lean.Name := closureStructs.papTargets c

def loopConvBody (f : Lean.Name) (conv : List ((Var × Ty) × Var)) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ y t cst e _ k =>
      let (ct, e') : Bool × Expr := match e with
        | .conv c x =>
          match c.layKind with
          | .unbox => (match conv.lookup (x.var, c.held) with | some u => (cst, .var { x with var := u }) | none => (cst, e))
          | .box | .rebox | .natBox | .natSmall | .retag | .reshape => (cst, e)
        | .call g ys => if g == f then (cst, .call g (ys ++ conv.map (Operand.of ·.2))) else (cst, e)
        | .lit .. | .var .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => (cst, e)
      .let y t ct e' k
    cases := fun _ x alts d => .cases x alts d }) () c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] loopConvBody

end

def loopPre (f : Lean.Name) (convs : List (Nat × Ty)) (keys : HashMap Var Ty.Lean) (ys : List Operand) (next : Nat) :
    List (Var × Place.TL × Expr) :=
  convs.zipIdx.filterMap fun ((i, ty), j) => do
    let y ← ys[i]?
    let key ← keys[y.var]?
    let e := (Expr.unbox ty y).withPlan (some (Hpl.Conversion.coerce key .obj ty (.arg f (ys.length + j)) none))
    return (next + j, Place.TL.stated key ty, e)

def loopConvCaller (f : Lean.Name) (convs : List (Nat × Ty)) (keys : HashMap Var Ty.Lean) (c : Code) (n : Nat) : Code × Nat := Code.walk (fun (n : Nat) _ fc => match fc with
  | .let z t cst e k =>
    let r := k n
    match e with
    | .call g ys =>
      if g == f then
        let pre : List (Var × Place.TL × Expr) := loopPre f convs keys ys r.2
        (Code.wrapPlain pre (.let z t cst (.call g (ys ++ pre.map (Operand.of ·.1))) r.1), r.2 + convs.length)
      else (.let z t cst e r.1, r.2)
    | _ => (.let z t cst e r.1, r.2)
  | .inc x m k => let r := k n; (.inc x m r.1, r.2)
  | .dec x k => let r := k n; (.dec x r.1, r.2)
  | .jp j ps jc b k =>
    let rb := b n
    let rk := k rb.2
    (.jp j ps jc rb.1 rk.1, rk.2)
  | .cases x alts d =>
    let ra := alts.foldl (fun (s : List (Nat × Code) × Nat) a =>
      (s.1 ++ [(a.1, (a.2 s.2).1)], (a.2 s.2).2)) ([], n)
    match d with
    | none => (.cases x ra.1 none, ra.2)
    | some c => let rc := c ra.2; (.cases x ra.1 (some rc.1), rc.2)
  | .jmp j xs => (.jmp j xs, n)
  | .ret x => (.ret x, n)
  | .unreachable => (.unreachable, n)) n c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] loopConvCaller

end

def loopConvApply (decls : List Decl) (d : Decl) (convs : List (Var × Ty)) : List Decl :=
  let plan := convs.zipIdx.filterMap fun ((x, ty), j) => do
    let i ← d.formals.findIdx? (·.x == x)
    let (_, t) ← d.params[i]?
    let y := d.firstVar + j
    let t := t.relay ty
    let t' := { t with facts := { t.facts with nat := false, range := false } }
    return (((x, ty), y), (y, t'), (i, ty))
  decls.map fun e =>
    if e.name == d.name then
      { d with formals := d.formals ++ plan.map (Decl.Param.plain ·.2.1), body := loopConvBody d.name (plan.map (·.1)) d.body }
    else if e.body.callees.contains d.name then
      { e with body := (loopConvCaller d.name (plan.map (·.2.2)) e.keyMap e.body e.firstVar).1 }
    else e

def loopConvRequired (d : Decl) (x : Var) (t : Ty) : Bool := Id.run do
  let some src := (d.formals.find? (·.x == x)).map (·.tl) | return false
  if src.lay != .obj then return false
  let incompatible := d.body.any fun
    | .let _ dst _ (.conv c a) _ =>
      c.layKind == Conv.Kind.unbox && a.var == x && c.held == t && (a.cast.isSome || !c.held.sameStorage t || !dst.lay.sameStorage t || src.key != dst.key ||
        (c.planned && !c.matchesCoercion src.key .obj t))
    | _ => catchall% false
  if incompatible then return false
  return allPaths (fun
    | .let _ _ _ (.conv c a) _ => c.layKind == Conv.Kind.unbox && a.var == x && c.held.sameStorage t
    | _ => catchall% false) {} d.body

def loopConvPlan (paps : Std.HashSet Lean.Name) (d : Decl) : Option (List (Var × Ty)) :=
  if !(d.internal && !d.once && !paps.contains d.name) then none else
  let selfs := d.body.calls.filterMap fun (f, ys) => if f == d.name then some ys else none
  if selfs.isEmpty then none else
  let inv := d.params.zipIdx.filter fun ((x, _), i) => selfs.all fun ys => ys[i]? == some (.of x)
  let convs := (deepUnboxes (inv.map (·.1.1)) d.body).eraseDups.filter fun (x, t) => loopConvRequired d x t
  if convs.isEmpty then none else some convs

def loopConvStep (paps : Std.HashSet Lean.Name) (s : List Decl × Array String) (name : Lean.Name) : List Decl × Array String :=
  match s.1.find? (·.name == name) with
  | none => s
  | some d =>
    match loopConvPlan paps d with
    | none => s
    | some convs =>
      (loopConvApply s.1 d convs,
       s.2 ++ convs.toArray.map fun (x, t) => s!"loopconv\t{d.name}\tx_{x}\t{t.show}")

def loopConversions (p : Program) : Program × Array String :=
  let paps : Std.HashSet Lean.Name := p.decls.foldl (fun s d => (papsIn d.body).foldl (·.insert ·) s) {}
  let r := (p.decls.map (·.name)).foldl (loopConvStep paps) (p.decls, #[])
  (p.withDecls r.1, r.2)

end Hpl.Unbox

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def loopconv : Pass Unit Unit phU phU where
  name := "loopconv"
  enabled c := !c.flags.off .loopconv
  run _ _ p := do return (.out (← logged (Unbox.loopConversions p)), ())

end Hpl.Pipeline.Passes
