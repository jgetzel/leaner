module

public import Hpl.Driver.Goals
public import Hpl.Pass.Cse

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageCseSpec : Prop :=
  StageRefines Passes.cse

def SafeCseSpec : Prop :=
  StageSafe Passes.cse

end Hpl.Goals
