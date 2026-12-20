module

public import Hpl.Driver.Goals
public import Hpl.Pass.RevPrefix

@[expose] public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageRevprefixSpec : Prop :=
  StageRefines Passes.revprefix

def StageRevprefixPermsSpec : Prop :=
  StageRefines Passes.revprefixPerms

def SafeRevprefixSpec : Prop :=
  StageSafe Passes.revprefix

def SafeRevprefixPermsSpec : Prop :=
  StageSafe Passes.revprefixPerms

end Hpl.Goals
