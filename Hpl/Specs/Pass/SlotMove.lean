module

public import Hpl.Driver.Goals
public import Hpl.Pass.SlotMove

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageSlotmoveSpec : Prop :=
  StageRefines Passes.slotmove

def SafeSlotmoveSpec : Prop :=
  StageSafe Passes.slotmove

end Hpl.Goals
