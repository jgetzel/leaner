module

public import Hpl.Driver.Goals
public import Hpl.Pass.Fold

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageFoldSpec : Prop :=
  StageRefines Passes.fold

def SafeFoldSpec : Prop :=
  StageSafe Passes.fold

end Hpl.Goals
