module

public import Hpl.Driver.Goals
public import Hpl.Pass.Drop

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageDropSpec : Prop :=
  StageRefines Passes.drop

def StageDropLowerSpec : Prop :=
  StageRefines Passes.dropLower

def SafeDropSpec : Prop :=
  StageSafe Passes.drop

def SafeDropLowerSpec : Prop :=
  StageSafe Passes.dropLower

end Hpl.Goals
