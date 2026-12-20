module

public import HplRt.Wf

@[expose] public section

namespace HplRt.Loop

inductive Step (σ β : Type) where
  | next (s : σ)
  | done (b : β)

variable {m : Type → Type} [Monad m] {σ β : Type}

@[specialize] def down (k : USize) (s : σ) (step : USize → σ → m (Step σ β)) (fin : σ → m β) : m β := do
  if h : k = 0 then fin s else
  match ← step k s with
  | .next s => down (k - 1) s step fin
  | .done b => pure b
termination_by k.toNat
decreasing_by
  have : k.toNat ≠ 0 := fun e => h (USize.toNat_inj.mp e)
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; simp; omega)]; simp; omega

@[specialize] def upLt (i n : USize) (s : σ) (step : (i : USize) → i < n → σ → m (Step σ β)) (fin : σ → m β) : m β := do
  if h : i < n then
    match ← step i h s with
    | .next s => upLt (i + 1) n s step fin
    | .done b => pure b
  else fin s
termination_by (n - i).toNat
decreasing_by exact usize_sub_succ_lt_of_lt h

@[inline] def up (i n : USize) (s : σ) (step : USize → σ → m (Step σ β)) (fin : σ → m β) : m β :=
  upLt i n s (fun i _ s => step i s) fin

def LoopSpec : Prop :=
  ∀ (m : Type → Type) [Monad m] (σ β : Type) (s : σ) (fin : σ → m β),
    (∀ (k : USize) (step : USize → σ → m (Step σ β)), down k s step fin = if k = 0 then fin s else do
      match ← step k s with
      | .next s => down (k - 1) s step fin
      | .done b => pure b) ∧
    (∀ (i n : USize) (step : (i : USize) → i < n → σ → m (Step σ β)), upLt i n s step fin = if h : i < n then (do
      match ← step i h s with
      | .next s => upLt (i + 1) n s step fin
      | .done b => pure b) else fin s)

end HplRt.Loop
