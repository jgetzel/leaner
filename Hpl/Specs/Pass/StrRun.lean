module

public import Hpl.Driver.Goals
public import Hpl.Pass.StrRun

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageStrrunPassSpec : Prop :=
  StageRefines Passes.strrunPass

def SafeStrrunPassSpec : Prop :=
  StageSafe Passes.strrunPass

end Hpl.Goals
