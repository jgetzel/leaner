module

public import Hpl.Driver.Goals
public import Hpl.Pass.Unbox.Loop

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageLoopconvSpec : Prop :=
  StageRefines Passes.loopconv

def SafeLoopconvSpec : Prop :=
  StageSafe Passes.loopconv

end Hpl.Goals
