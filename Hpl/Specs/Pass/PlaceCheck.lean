module

public import Hpl.Driver.Goals
public import Hpl.Pass.PlaceCheck
public import Hpl.Spec.Place

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def ValTySoundSpec : Prop :=
  ∀ (G : Place.Types) (h : Array Cell) (n : Nat) (tl : Place.TL) (v : Val), Place.valTy G h n tl v = true → Place.ValTy G h tl v

def ValTyCompleteSpec : Prop :=
  ∀ (G : Place.Types) (h : Array Cell) (tl : Place.TL) (v : Val), Place.ValTy G h tl v → ∃ n, Place.valTy G h n tl v = true

end Hpl.Goals
