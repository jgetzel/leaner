module

public import Hpl.Driver.Goals
public import Hpl.Pass.Nest

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageNestSpec : Prop :=
  StageRefines Passes.nest

def SafeNestSpec : Prop :=
  StageSafe Passes.nest

end Hpl.Goals
