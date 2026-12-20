module

public import Hpl.Driver.Goals
public import Hpl.Pass.Late

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageLateSpec : Prop :=
  StageRefines Passes.late

def SafeLateSpec : Prop :=
  StageSafe Passes.late

end Hpl.Goals
