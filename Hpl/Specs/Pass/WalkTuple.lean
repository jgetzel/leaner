module

public import Hpl.Driver.Goals
public import Hpl.Pass.WalkTuple

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageWalksSpec : Prop :=
  StageRefines Passes.walks

def SafeWalksSpec : Prop :=
  StageSafe Passes.walks

end Hpl.Goals
