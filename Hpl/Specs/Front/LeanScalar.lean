module

public import Hpl.Front.LeanScalar

public section

namespace Hpl

def LeanScalarSpec : Prop :=
  (∀ s : Sc, Sc.ofConst? false s.leanName = some s) ∧
  (∀ s : Sc, Sc.ofTag? s.tag = some s) ∧
  (∀ s : Sc, Sc.all.contains s = true)

end Hpl
