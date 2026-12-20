module

public import Hpl.Pass.Narrow.Cols

public section

namespace Hpl.Narrow

def NarrowColsSpec : Prop :=
  ∀ (p : Program) (g : Lean.Name) (ps : List Nat), (natArrays p)[g]? = some ps →
    ∃ d ∈ p.decls, d.name = g ∧ ∀ i ∈ ps, i < d.params.length

end Hpl.Narrow
