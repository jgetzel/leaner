module

public import Hpl.Pass.Unique.Lattice

@[expose] public section

namespace Hpl.Unique

open Std

def LatticeSpec : Prop :=
  (∀ (s t : St) (sp : Option Spine) (fs : List (Nat × St)), meetU s t = .uniq sp fs →
    (∃ a b, s = .uniq a b) ∧ (∃ a b, t = .uniq a b)) ∧
  (∀ (s : St), St.eqb s s = true) ∧
  (∀ (s : St), St.eqb s.erase s.erase = true) ∧
  (∀ (d : Nat) (o : Origin), trunc d (.sh o) = .sh o) ∧
  (∀ (sp : Option Spine) (fs : List (Nat × St)), ∃ r, sig (.uniq sp fs) = "u" ++ r)

end Hpl.Unique
