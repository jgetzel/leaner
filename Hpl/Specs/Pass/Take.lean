module

public import Hpl.Driver.Goals
public import Hpl.Pass.Take

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageTakeSpec : Prop :=
  StageRefines Passes.take

def SafeTakeSpec : Prop :=
  StageSafe Passes.take

end Hpl.Goals
