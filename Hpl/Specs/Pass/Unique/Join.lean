module

public import Hpl.Pass.Unique.Join

@[expose] public section

namespace Hpl.Unique

open Std

def JoinSpec : Prop :=
  (∀ (R : Rules) (c : Ctx) (keep : Var → Bool) (js : List (Nat × HashMap Var St)),
    R.joinCut = false → R.meet c keep js = js.head?.map (·.2)) ∧
  (∀ (c : Ctx) (keep : Var → Bool), meetMaps c keep [] = none) ∧
  (∀ (c : Ctx) (x : Var) (sa sb : Option Spine) (fa fb : List (Nat × St)) (na nb : Nat),
    ∃ sp fs, meetSt c x (.uniq sa fa, na) (.uniq sb fb, nb) = .uniq sp fs) ∧
  (∀ (c : Ctx) (x : Var) (o : Origin) (s : St) (na nb : Nat), ∃ o', meetSt c x (.sh o, na) (s, nb) = .sh o')

end Hpl.Unique
