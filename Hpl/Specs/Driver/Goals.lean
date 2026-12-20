module

public import Hpl.Driver.Goals
public import Hpl.Pass.PlaceCheck

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def SemRefinesTransSpec : Prop :=
  ∀ {E A sem cx cx'} (h : SemRefines E A sem cx) (h' : Refines E A cx cx'), SemRefines E A sem cx'

def ComposeSpec : Prop :=
  (∀ n, StageNamed n) → Capstone

def ComposeAtSpec : Prop :=
  (∀ k, StageAt k) → Capstone

def ComposeSafeAtSpec : Prop :=
  (∀ k, SafeAt k) → ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap),
      Admitted c L p0 → pipeline c p0 = .ok (q, tr) → Safe L.entries L.args (L.cx tr 0) →
      Safe L.entries L.args (L.cx tr (tr.size - 1))

def ComposeSafeSpec : Prop :=
  (∀ n, SafeNamed n) → ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap),
      Admitted c L p0 → pipeline c p0 = .ok (q, tr) → Safe L.entries L.args (L.cx tr 0) →
      Safe L.entries L.args (L.cx tr (tr.size - 1))

def CastsTransparentSpec : Prop :=
  ∀ (cx : Ctx) (P : Program) (f : Name) (args : List OV) (s n : Nat), cx.casts = none →
      (run (checked Place.castCheck cx P) f args s n).result matches .ok _ → ∃ n', run cx f args s n' = run (checked Place.castCheck cx P) f args s n

end Hpl.Goals
