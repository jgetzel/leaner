module

public import Hpl.Driver.Goals
public import Hpl.Pass.Trmc

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageTrmcSpec : Prop :=
  StageRefines Passes.trmc

def SafeTrmcSpec : Prop :=
  StageSafe Passes.trmc

end Hpl.Goals
