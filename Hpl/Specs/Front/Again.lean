module

public import Hpl.Front.Again

@[expose] public section

namespace Hpl

def AgainSpec : Prop :=
  (∀ (M : Code.Measure) (c : Code), (M.out c).map Subtype.val = c.out) ∧
  (∀ {ρ β : Type} (M : Code.Measure) (step : ρ → (c : Code) → (ρ → M.Below c → β) → β) (r : ρ) (c : Code),
    Code.rewriteAgain M step r c = step r c (fun r' a => Code.rewriteAgain M step r' a.1)) ∧
  (∀ {ρ : Type} (M : Code.Measure) (sc : Code.Scope ρ) (r : ρ) (c : Code),
    M.descend (m := Id) sc r c (fun _ a => pure a.1) = pure c)

end Hpl
