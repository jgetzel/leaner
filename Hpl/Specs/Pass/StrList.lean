module

public import Hpl.Driver.Goals
public import Hpl.Pass.StrList

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageStrlistSpec : Prop :=
  StageRefines Passes.strlist

def SafeStrlistSpec : Prop :=
  StageSafe Passes.strlist

end Hpl.Goals
