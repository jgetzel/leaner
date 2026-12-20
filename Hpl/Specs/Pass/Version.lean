module

public import Hpl.Driver.Goals
public import Hpl.Pass.Version

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageVersionSpec : Prop :=
  StageRefines Passes.version

def SafeVersionSpec : Prop :=
  StageSafe Passes.version

end Hpl.Goals
