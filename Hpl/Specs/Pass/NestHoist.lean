module

public import Hpl.Driver.Goals
public import Hpl.Pass.NestHoist

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageNestHoistSpec : Prop :=
  StageRefines Passes.nestHoist

def SafeNestHoistSpec : Prop :=
  StageSafe Passes.nestHoist

end Hpl.Goals
