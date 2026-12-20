module

public import Hpl.Driver.Goals
public import Hpl.Pass.ParJoin

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageJoinSpec : Prop :=
  StageRefines Passes.join

def SafeJoinSpec : Prop :=
  StageSafe Passes.join

end Hpl.Goals
