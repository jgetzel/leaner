module

public import Hpl.Driver.Goals
public import Hpl.Pass.Fuse.Program

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageFuseSpec : Prop :=
  StageRefines Passes.fuse

def SafeFuseSpec : Prop :=
  StageSafe Passes.fuse

end Hpl.Goals
