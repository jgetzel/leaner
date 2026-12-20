module

public import Hpl.Driver.Goals
public import Hpl.Pass.Redirect

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageLateCallsSpec : Prop :=
  StageRefines Passes.lateCallsEarly ∧ StageRefines Passes.lateCallsLate

def StageRtlibSpec : Prop :=
  StageRefines Passes.rtlibEarly ∧ StageRefines Passes.rtlibLate

def StageLibcallInstSpec : Prop :=
  StageRefines Passes.libcallInst

def SafeLateCallsSpec : Prop :=
  StageSafe Passes.lateCallsEarly ∧ StageSafe Passes.lateCallsLate

def SafeRtlibSpec : Prop :=
  StageSafe Passes.rtlibEarly ∧ StageSafe Passes.rtlibLate

def SafeLibcallInstSpec : Prop :=
  StageSafe Passes.libcallInst

end Hpl.Goals
