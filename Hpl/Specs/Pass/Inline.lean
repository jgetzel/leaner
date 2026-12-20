module

public import Hpl.Driver.Goals
public import Hpl.Pass.Inline
public import Hpl.Pass.PlaceCheck

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageInlineSpec : Prop :=
  StageRefines Passes.inline ∧ StageRefines Passes.inlineLate ∧ StageRefines Passes.inlineLibcall

def SafeInlineSpec : Prop :=
  StageSafe Passes.inline ∧ StageSafe Passes.inlineLate ∧ StageSafe Passes.inlineLibcall

def StageInlineCastsSpec : Prop :=
  StageCasts Place.castCheck Passes.inline

end Hpl.Goals
