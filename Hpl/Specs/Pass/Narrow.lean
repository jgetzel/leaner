module

public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageNarrowSpec : Prop :=
  StageRefines Passes.narrow

def SafeNarrowSpec : Prop :=
  StageSafe Passes.narrow

end Hpl.Goals
