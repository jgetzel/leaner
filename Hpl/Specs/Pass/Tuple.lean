module

public import Hpl.Driver.Goals
public import Hpl.Pass.Tuple

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageTuplePassSpec : Prop :=
  StageRefines Passes.tuplePass

def StageTupleHintsSpec : Prop :=
  StageRefines Passes.tupleHints

def SafeTuplePassSpec : Prop :=
  StageSafe Passes.tuplePass

def SafeTupleHintsSpec : Prop :=
  StageSafe Passes.tupleHints

end Hpl.Goals
