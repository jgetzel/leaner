module

public import Gear.Fix
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Gear.Fix

open Std (HashSet)

def Steps {α : Type} (step : α → Step α) : Nat → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ a', step a = .next a' ∧ Steps step n a' b

def FixSpec : Prop :=
  (∀ {α : Type} (step : α → Step α) (fuel : Nat) (a b : α),
    iterate step fuel a = .converged b ↔ ∃ n < fuel, ∃ c, Steps step n a c ∧ step c = .stop b) ∧
  (∀ {α : Type} (step : α → Step α) (fuel : Nat) (a b : α),
    iterate step fuel a = .fuelOut b ↔ Steps step fuel a b) ∧
  (∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (univ : List α) (add : HashSet α → α → Bool) (s : HashSet α),
    (∀ x, x ∈ s → x ∈ lfp univ add s) ∧
    (∀ x ∈ univ, add (lfp univ add s) x = true → x ∈ lfp univ add s) ∧
    (∀ x, x ∈ lfp univ add s → x ∈ s ∨ x ∈ univ)) ∧
  (∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (start : List α) (keep : HashSet α → α → Bool),
    (∀ x, x ∈ gfp start keep → x ∈ start) ∧
    (∀ x, x ∈ gfp start keep → keep (gfp start keep) x = true))

def WorklistSpec : Prop :=
  ∀ {φ σ : Type} [BEq φ] [Hashable φ] [LawfulBEq φ] [LawfulHashable φ] (n : Nat) (reads : Nat → List φ)
    (step : σ → Nat → σ × List φ) (budget : Nat) (s s' : σ),
    (∀ t i, (∀ f ∈ (step t i).2, f ∉ reads i) → (step (step t i).1 i).2 = []) →
    (∀ t i j, (step t j).2 = [] → (∀ f ∈ (step t i).2, f ∉ reads j) → (step (step t i).1 j).2 = []) →
    worklist n reads step budget s = .converged s' → ∀ i < n, (step s' i).2 = []

def RoundsSpec : Prop :=
  ∀ {φ σ β : Type} [BEq φ] [Hashable φ] [LawfulBEq φ] [LawfulHashable φ] (n : Nat) (reads : Nat → List φ)
    (step : σ → Nat → β) (merge : σ → Array (Nat × β) → σ × List φ) (fuel : Nat) (s s' : σ),
    (∀ t (rs : Array (Nat × β)) j, (merge t #[(j, step t j)]).2 = [] → (∀ f ∈ (merge t rs).2, f ∉ reads j) →
      (merge (merge t rs).1 #[(j, step (merge t rs).1 j)]).2 = []) →
    (∀ t (rs : Array (Nat × β)), (∀ p ∈ rs, (merge t #[(p.1, p.2)]).2 = []) → (merge t rs).2 = [] ∧ (merge t rs).1 = t) →
    rounds n reads step merge fuel s = .converged s' → ∀ i < n, (merge s' #[(i, step s' i)]).2 = []

def TracedSpec : Prop :=
  ∀ {φ σ β : Type} [BEq φ] [Hashable φ] [LawfulBEq φ] [LawfulHashable φ] (n : Nat) (reads : Nat → List φ)
    (step : σ → Nat → β) (merge : σ → Array (Nat × β) → σ × List φ) (diff : σ → σ → Std.HashSet φ) (fresh : Nat → Bool)
    (prior : Trace σ β) (fuel : Nat) (s : σ),
    (∀ t t' i, (∀ f ∈ reads i, f ∉ diff t t') → step t i = step t' i) →
    (∀ t (rs : Array (Nat × β)) i, (∀ f ∈ reads i, f ∉ (merge t rs).2) → step (merge t rs).1 i = step t i) →
    (∀ p ∈ prior.rounds, ∀ i b, fresh i = false → p.2[i]? = some b → b = step p.1 i) →
    (traced n reads step merge diff fresh prior fuel s).1 = (traced n reads step merge diff (fun _ => true) {} fuel s).1

end Gear.Fix
