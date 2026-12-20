module

public import Hpl.Pass.Unique.RedArg
public import Hpl.Driver.Goals

@[expose] public section

namespace Hpl.Unique

open Std

def RedArgSpec : Prop :=
  (∀ (p : Program), ((deriveRedArg p).1.decls.map fun d => (d.name, d.params, d.body)) = p.decls.map fun d => (d.name, d.params, d.body)) ∧
  (∀ (p : Program), (deriveRedArg p).1.exts = p.exts) ∧
  (∀ (p : Program) (g : Lean.Name), g ∈ (deriveRedArg p).2 → (Prim.redArgOf? g).isSome)

end Hpl.Unique

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

def StageRedargSpec : Prop :=
  StageRefines Passes.redarg

def SafeRedargSpec : Prop :=
  StageSafe Passes.redarg

end Hpl.Goals
