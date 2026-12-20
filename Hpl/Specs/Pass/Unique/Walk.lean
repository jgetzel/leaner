module

public import Hpl.Pass.Unique.Walk

@[expose] public section

namespace Hpl.Unique

open Std

def WalkSpec : Prop :=
  (∀ (n : Nat) (c : Code), (nodes n c).map (·.1) = List.range' n (size c)) ∧
  (∀ (p : Program) (d : Decl) (declOf : HashMap Lean.Name Decl) (extOf : HashMap Lean.Name ExtFn) (x : Var),
    (Base.ofDecl p d declOf extOf).rc.objs.contains x = true ↔ ∃ t, (x, t) ∈ Place.lays (d.params ++ Code.binders d.body) ∧ t.holds = true) ∧
  (∀ (p : Program) (d : Decl) (declOf : HashMap Lean.Name Decl) (extOf : HashMap Lean.Name ExtFn),
    (Base.ofDecl p d declOf extOf).p = p ∧ (Base.ofDecl p d declOf extOf).d = d ∧
    (Base.ofDecl p d declOf extOf).jparams = {} ∧ (Base.ofDecl p d declOf extOf).jlive = {})

end Hpl.Unique
