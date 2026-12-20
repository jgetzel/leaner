module

public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageFrozenSpec : Prop :=
  StageRefines Passes.frozen

def SafeFrozenSpec : Prop :=
  StageSafe Passes.frozen

end Hpl.Goals
