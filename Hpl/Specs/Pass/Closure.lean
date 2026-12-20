module

public import Hpl.Driver.Goals
public import Hpl.Pass.Closure

@[expose] public section

namespace Hpl.Closure
open Hpl.Goals Hpl.Pipeline

def ClosureSpec : Prop := StageRefines Passes.closure ∧ StageSafe Passes.closure

end Hpl.Closure

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageClosureSpec : Prop :=
  StageRefines Passes.closure

def SafeClosureSpec : Prop :=
  StageSafe Passes.closure

end Hpl.Goals
