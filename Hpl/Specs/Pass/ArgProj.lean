module

public import Hpl.Driver.Goals
public import Hpl.Pass.ArgProj

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageArgprojSpec : Prop :=
  StageRefines Passes.argproj

def StageArgprojLateSpec : Prop :=
  StageRefines Passes.argprojLate

def SafeArgprojSpec : Prop :=
  StageSafe Passes.argproj

def SafeArgprojLateSpec : Prop :=
  StageSafe Passes.argprojLate

end Hpl.Goals
