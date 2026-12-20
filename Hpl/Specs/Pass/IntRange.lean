module

public import Hpl.Driver.Goals
public import Hpl.Pass.IntRange

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageRcSpec : Prop :=
  StageRefines Passes.rc

def SafeRcSpec : Prop :=
  StageSafe Passes.rc

end Hpl.Goals
