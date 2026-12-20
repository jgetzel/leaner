module

public import Hpl.Front.ExprView

@[expose] public section

namespace Hpl

def ExprViewSpec : Prop :=
  (∀ e : Expr, e.mapNames (fun _ n => n) = e) ∧
  (∀ (r : Expr.NameRole → Lean.Name → Lean.Name) (e : Expr), (e.mapNames r).refs = e.refs.map fun p => (p.1, r p.1 p.2)) ∧
  (∀ (r : Expr.NameRole → Lean.Name → Lean.Name) (e : Expr), (e.mapNames r).ops = e.ops) ∧
  (∀ e : Expr, e.closFns = (e.refs.filter fun p => p.1 matches .pap _ | .clo _).map (·.2)) ∧
  (∀ (g : Lean.Name) (ys : List Operand), (Expr.call g ys).refs = [(.call, g)]) ∧
  (∀ (g : Lean.Name) (ys : List Operand), (Expr.prim g ys).refs = [(.prim, g)]) ∧
  (∀ (g : Lean.Name) (s : String) (n : Nat) (ys : List Operand), (Expr.pap g s n ys).refs = [(.pap ys.length, g)]) ∧
  (∀ v : SVal, (Expr.lit (.static v)).refs.map (·.2) = v.clos.map (·.1)) ∧
  (∀ e : Expr, (∀ g ys, e ≠ .call g ys) → (∀ g ys, e ≠ .prim g ys) → (∀ g s n ys, e ≠ .pap g s n ys) → (∀ v, e ≠ .lit (.static v)) → e.refs = [])

end Hpl
