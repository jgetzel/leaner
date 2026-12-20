module

public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageBextsSpec : Prop :=
  StageRefines Passes.bexts

def SafeBextsSpec : Prop :=
  StageSafe Passes.bexts

end Hpl.Goals
