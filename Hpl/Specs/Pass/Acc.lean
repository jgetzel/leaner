module

public import Hpl.Driver.Goals
public import Hpl.Pass.Acc

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageAccSpec : Prop :=
  ∀ w, StageRefines (Passes.acc w)

def SafeAccSpec : Prop :=
  ∀ w, StageSafe (Passes.acc w)

end Hpl.Goals
