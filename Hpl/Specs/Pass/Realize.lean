module

public import Hpl.Driver.Goals
public import Hpl.Pass.Realize
public import Hpl.Pass.CellLeaves

@[expose] public section

namespace Hpl.Realize
open Hpl.Goals Hpl.Pipeline

def reshapes (d : Decl) : Bool :=
  d.body.any fun | .let _ _ _ (.conv c _) _ => c.layKind == .reshape | _ => catchall% false

def NodeFree (p : Program) : Prop := ∀ d ∈ p.decls, reshapes d = false

def RealizeSpec : Prop :=
  StageRefines (Passes.withLeaves Passes.realize) ∧ StageSafe (Passes.withLeaves Passes.realize) ∧
    ∀ (rebuild : Bool) (word : Nat) (p q : Program) (log : Array String), Realize.program rebuild word p = .ok (q, log) → NodeFree q

end Hpl.Realize
