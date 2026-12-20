module

public import Hpl.Driver.Goals
public import Hpl.Pass.Hoist

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageHoistSpec : Prop :=
  StageRefines Passes.hoist

def StageUswapsSpec : Prop :=
  StageRefines Passes.uswaps

def StageRcInsertSpec : Prop :=
  StageRefines Passes.rcInsert

def StageHoistLateSpec : Prop :=
  StageRefines Passes.hoistLate

def SafeHoistSpec : Prop :=
  StageSafe Passes.hoist

def SafeUswapsSpec : Prop :=
  StageSafe Passes.uswaps

def SafeRcInsertSpec : Prop :=
  StageSafe Passes.rcInsert

def SafeHoistLateSpec : Prop :=
  StageSafe Passes.hoistLate

end Hpl.Goals
