module

public import Hpl.Driver.Goals
public import Hpl.Pass.CallPat

@[expose] public section

namespace Hpl.CallPat
open Hpl.Goals Hpl.Pipeline

def CallPatSpec : Prop := StageRefines Passes.callpat ∧ StageSafe Passes.callpat

end Hpl.CallPat

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageCallpatSpec : Prop :=
  StageRefines Passes.callpat

def StageCopyretsSpec : Prop :=
  StageRefines Passes.copyrets

def SafeCallpatSpec : Prop :=
  StageSafe Passes.callpat

def SafeCopyretsSpec : Prop :=
  StageSafe Passes.copyrets

end Hpl.Goals
