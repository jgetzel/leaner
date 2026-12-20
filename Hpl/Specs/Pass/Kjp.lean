module

public import Hpl.Driver.Goals
public import Hpl.Pass.Kjp

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageKjpSpec : Prop :=
  StageRefines Passes.kjp ∧ StageRefines Passes.kjpLate

def StageJpfieldsSpec : Prop :=
  StageRefines Passes.jpfields

def SafeKjpSpec : Prop :=
  StageSafe Passes.kjp ∧ StageSafe Passes.kjpLate

def SafeJpfieldsSpec : Prop :=
  StageSafe Passes.jpfields

end Hpl.Goals
