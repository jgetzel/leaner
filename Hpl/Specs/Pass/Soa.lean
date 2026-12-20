module

public import Hpl.Driver.Goals
public import Hpl.Pass.Soa

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageSoaSpec : Prop :=
  StageRefines Passes.soa

def SafeSoaSpec : Prop :=
  StageSafe Passes.soa

end Hpl.Goals
