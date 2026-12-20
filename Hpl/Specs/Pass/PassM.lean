module

public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageHideSpec : Prop :=
  StageRefines Passes.hide

def StageCheckpointSpec : Prop :=
  ∀ w, StageRefines (Passes.checkpoint w)

def StageRestoreSpec : Prop :=
  StageRefines Passes.restore

def SafeHideSpec : Prop :=
  StageSafe Passes.hide

def SafeCheckpointSpec : Prop :=
  ∀ w, StageSafe (Passes.checkpoint w)

def SafeRestoreSpec : Prop :=
  StageSafe Passes.restore

end Hpl.Goals
