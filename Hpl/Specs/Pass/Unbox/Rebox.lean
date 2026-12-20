module

public import Hpl.Driver.Goals
public import Hpl.Pass.Unbox.Rebox

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageReboxSpec : Prop :=
  StageRefines Passes.rebox

def SafeReboxSpec : Prop :=
  StageSafe Passes.rebox

end Hpl.Goals
