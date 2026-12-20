module

public import Hpl.Driver.Goals
public import Hpl.Pass.OpenPrim

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageOpenSpec : Prop :=
  StageRefines Passes.«open»

def SafeOpenSpec : Prop :=
  StageSafe Passes.«open»

end Hpl.Goals
