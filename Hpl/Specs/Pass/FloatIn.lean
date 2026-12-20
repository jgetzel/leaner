module

public import Hpl.Driver.Goals
public import Hpl.Pass.FloatIn

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageFloatinSpec : Prop :=
  StageRefines Passes.floatin

def SafeFloatinSpec : Prop :=
  StageSafe Passes.floatin

end Hpl.Goals
