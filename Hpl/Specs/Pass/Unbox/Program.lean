module

public import Hpl.Driver.Goals
public import Hpl.Pass.Unbox.Program
public import Hpl.Pass.CellLeaves

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageUnboxSpec : Prop :=
  StageRefines (Passes.withLeaves Passes.unbox)

def SafeUnboxSpec : Prop :=
  StageSafe (Passes.withLeaves Passes.unbox)

end Hpl.Goals
