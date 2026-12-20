module

public import Hpl.Front.CodeKit

@[expose] public section

namespace Hpl

def CodeKitSpec : Prop :=
  (∀ (ls : List (Var × Place.TL × Bool × Expr)) (k : Code),
    (Code.wrapLets ls k).binders = ls.map (fun q => (q.1, q.2.1)) ++ k.binders) ∧
  (∀ (ls : List (Var × Place.TL × Expr)) (k : Code),
    Code.wrapPlain ls k = Code.wrapLets (ls.map fun q => (q.1, q.2.1, false, q.2.2)) k) ∧
  (∀ (ls : Array (Var × Place.TL × Expr)) (k : Code), Code.wrapPlainArr ls k = Code.wrapPlain ls.toList k) ∧
  (∀ (c : Code) (x : Var) (e : Expr), (Code.defs c)[x]? = some e → ∃ t ct k, Code.let x t ct e k ∈ c.nodes) ∧
  (∀ (c : Code) (x : Var) (t : Place.TL) (ct : Bool) (e : Expr),
    (x, t, ct, e) ∈ c.letList ↔ ∃ k, Code.let x t ct e k ∈ c.nodes) ∧
  (∀ (c : Code) (x : Var) (τ : Ty), (Code.tyMap c)[x]? = some τ → ∃ t, (x, t) ∈ c.binders ∧ t.lay = τ) ∧
  (∀ (d : Decl) (x : Var) (t : Place.TL), d.tlMap[x]? = some t → (x, t) ∈ d.binders) ∧
  (∀ (c : Code) (g : Lean.Name), g ∈ c.closFns ↔ ∃ n ∈ c.nodes, ∃ e, n.letExpr? = some e ∧ g ∈ e.closFns) ∧
  (∀ (s : Slot), s.ty = (match s with | .obj _ => .obj | .usize _ => .usize | .scalar _ _ t => t))

end Hpl
