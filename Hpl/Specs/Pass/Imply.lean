module

public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageImplySpec : Prop :=
  StageRefines Passes.imply

def SafeImplySpec : Prop :=
  StageSafe Passes.imply

end Hpl.Goals
