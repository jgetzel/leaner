module

public import Hpl.Specs.FuelInterp
public import Hpl.Specs.Defs.Refines

public section

namespace Hpl.Pass
open Hpl.Interp

namespace Refines

variable {E : Lean.Name → Prop} {A : Lean.Name → List OV → Prop}

end Refines

@[expose] def Through (f f' : Out → M Out) : Prop :=
  ∀ o (s s2 : St) o2, (∀ j vs e, o ≠ .jmp j vs e) → (f o).run s = .ok (o2, s2) →
    o2 = o ∧ s2 = s ∧ ∀ o' (s' : St), (∀ j vs e, o' ≠ .jmp j vs e) → (f' o').run s' = .ok (o', s')

end Hpl.Pass
