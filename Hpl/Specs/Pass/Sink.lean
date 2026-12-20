module

public import Hpl.Driver.Goals
public import Hpl.Pass.Sink

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageUnshareSpec : Prop :=
  StageRefines Passes.unshare

def StageSinkSpec : Prop :=
  StageRefines Passes.sink

def SafeUnshareSpec : Prop :=
  StageSafe Passes.unshare

def SafeSinkSpec : Prop :=
  StageSafe Passes.sink

end Hpl.Goals
