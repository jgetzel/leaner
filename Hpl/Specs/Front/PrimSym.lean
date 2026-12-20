module

public import Hpl.Front.PrimSym

public section

namespace Hpl.Prim

def SymSpec : Prop :=
  (syms.map Sym.sym).Nodup ∧
  (∀ r ∈ syms, r.sym ≠ "") ∧
  (∀ r ∈ syms, r.op = none → ∀ p ∈ rows, p.op.sym? ≠ some r.sym) ∧
  (∀ r ∈ syms, ∀ o, r.op = some o → r.uniq = o.uniq ∧ r.twins = o.twins ∧ o.sym? = some r.sym ∧ ∃ p ∈ rows, p.op = o) ∧
  (∀ p ∈ rows, ∀ q ∈ rows, p.op.sym? = q.op.sym? → p.op.sym?.isSome → p.op.uniq = q.op.uniq) ∧
  (∀ r ∈ syms, ∀ d ∈ r.redirect, d.checked.isSome → d.when = .rt)

end Hpl.Prim
