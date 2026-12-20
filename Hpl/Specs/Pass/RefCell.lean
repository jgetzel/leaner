module

public import Hpl.Driver.Goals
public import Hpl.Pass.RefCell

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageRefcellSpec : Prop :=
  StageRefines Passes.refcell

def SafeRefcellSpec : Prop :=
  StageSafe Passes.refcell

end Hpl.Goals
