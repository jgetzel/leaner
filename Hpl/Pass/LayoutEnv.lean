module

public import Hpl.Front.IR.Decl

public section

section
namespace Hpl.Layout
open Std

abbrev Env := HashMap Var Ty

def has (Γ : Env) (x : Var) (t : Ty) : Bool :=
  match Γ[x]? with
  | some t' => Ty.sameRep t' t
  | none => false

def envOf (d : Decl) : Env := d.foldBinders (fun m x t => m.insert x t.lay) {}

def inverseSource? (sameBox : Ty → Bool) (outer : Conv) (dst : Ty.Lean)
    (inner : Conv) (mid : Ty.Lean) (x : Operand) : Option Operand := do
  guard (x.cast.isNone && outer.inverts (outer.kind dst) inner (inner.kind mid) sameBox)
  return x

structure BoxSource where
  key : Ty.Lean
  conv : Conv
  arg : Operand

@[inline] def boxSource? (e : Expr) (key : Thunk Ty.Lean) : Option BoxSource := do
  let (conv, arg) ← e.conv?
  let key := key.get
  guard (conv.kind key == .box)
  return { key, conv, arg }

@[inline] def unboxSource? (c : Conv) (key : Ty.Lean) (box : Thunk (Option BoxSource)) : Option Operand := do
  guard (c.kind key == .unbox)
  let b ← box.get
  inverseSource? (Ty.sameBox {} {} []) c key b.conv b.key b.arg

end Hpl.Layout
end

section
namespace Hpl.Layout
open Std

def readsC (c : Code) : List Var := c.collect fun
  | .let _ _ _ e _ => Expr.vars e
  | .cases x .. | .ret x => [x.var]
  | .inc x _ _ | .dec x _ => [x]
  | .jmp _ xs => xs.map (·.var)
  | .jp .. | .unreachable => []

section
set_option linter.unusedSimpArgs false

attribute [irreducible] readsC

end

end Hpl.Layout
end
