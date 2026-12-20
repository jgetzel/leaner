module

public import Hpl.Driver.Goals
public import Hpl.Pass.PlaceCheck
public import Hpl.Pass.PlaceElab

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageImportSpec : Prop :=
  StageRefines Passes.«import»

def SafeImportSpec : Prop :=
  StageSafe Passes.«import»

def ImportCastsSpec : Prop :=
  ∀ (c : Cfg) (L : LeanSide) (p0 q : Program) (tr : Array Snap), Admitted c L p0 → pipeline c p0 = .ok (q, tr) →
      Safe L.entries L.args (L.cx tr 0) → Safe L.entries L.args (checked Place.castCheck (L.cx tr 0) (Snap.at tr 0).prog)

end Hpl.Goals
