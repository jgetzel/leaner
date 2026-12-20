module

public import Hpl.Driver.Goals
public import Hpl.Pass.Unbox.Const

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageConstconvSpec : Prop :=
  StageRefines Passes.constconv

def SafeConstconvSpec : Prop :=
  StageSafe Passes.constconv

end Hpl.Goals
