module

public import Hpl.Pass.Unique.Facts

@[expose] public section

namespace Hpl.Unique

open Std

def FactsSpec : Prop :=
  (∀ (R : Rules) (p0 : Program) (inferable entryInferable exported outside : Lean.Name → Bool),
    (factsWith R p0 inferable entryInferable exported outside).prog.decls.map (·.name) = p0.decls.map (·.name)) ∧
  (∀ (R : Rules) (p0 : Program) (inferable entryInferable exported outside : Lean.Name → Bool),
    (∀ d ∈ p0.decls, d.frees = []) →
    ∀ d ∈ (factsWith R p0 inferable entryInferable exported outside).prog.decls, ∀ x ∈ d.frees, x ∈ (d.params ++ Code.binders d.body).map (·.1))

end Hpl.Unique
