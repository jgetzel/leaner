module

public import Hpl.Front.Analysis
open Gear

@[expose] public section

namespace Hpl.Analysis

open Std

def InterprocSpec : Prop :=
  (∀ {R V : Type} (rs : List (Decl × R)) (calls : R → Array (Lean.Name × Nat × V)) (live : Decl → Bool) (g : Lean.Name) (j : Nat) (v : V),
    v ∈ ((atParam rs calls live)[(g, j)]?).getD #[] ↔ ∃ d r, (d, r) ∈ rs ∧ live d = true ∧ (g, j, v) ∈ calls r) ∧
  (∀ {R V : Type} (rs : List (Decl × R)) (calls : R → Array (Lean.Name × Nat × V)) (g : Lean.Name),
    (called rs calls).contains g = true ↔ ∃ d r j v, (d, r) ∈ rs ∧ (g, j, v) ∈ calls r) ∧
  (∀ {σ V R : Type} (decls : List Decl) (walk : σ → Decl → R) (calls : R → Array (Lean.Name × Nat × V))
    (live : Std.HashSet Lean.Name → Decl → Bool) (step : σ → List (Decl × R) → HashMap (Lean.Name × Nat) (Array V) → σ)
    (measure : σ → Nat) (s : σ),
    interproc decls walk calls live step measure s = Fix.shrink measure (fun s =>
      let rs := decls.map fun d => (d, walk s d)
      step s rs (atParam rs calls (live (called rs calls)))) s)

end Hpl.Analysis
