module

public import Hpl.Front.Spec.Key

@[expose] public section

namespace Hpl

def SpecKeySpec : Prop :=
  (∀ (r : Made) (k k' : SpecKey), r.isHpl = true → k.name r = k'.name r → k.head = k'.head) ∧
  (∀ (r : Made) (k k' : SpecKey), k.head = k'.head → k.inst.map SpecInst.tag = k'.inst.map SpecInst.tag → k.name r = k'.name r) ∧
  (∀ (f : SpecFacts) (n : Lean.Name), f.isEmpty = true → f.name n = n) ∧
  (∀ (f f' : SpecFacts) (n n' : Lean.Name), f.isEmpty = false → f'.isEmpty = false →
    (f.name n = f'.name n' ↔ n = n' ∧ f.tag = f'.tag))

end Hpl
