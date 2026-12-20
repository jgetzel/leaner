module

public import Hpl.Driver.Goals
public import Hpl.Pass.Nonblocking
public import Hpl.Pass.Facts

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageFactsSpec : Prop :=
  StageRefines Passes.facts

def SafeFactsSpec : Prop :=
  StageSafe Passes.facts

end Hpl.Goals
