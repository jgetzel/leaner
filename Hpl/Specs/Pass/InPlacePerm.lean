module

public import Hpl.Driver.Goals
public import Hpl.Pass.InPlacePerm

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageInplacePermSpec : Prop :=
  StageRefines Passes.inplacePerm

def SafeInplacePermSpec : Prop :=
  StageSafe Passes.inplacePerm

end Hpl.Goals
