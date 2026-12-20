module

public import Hpl.Specs.WP

@[expose] public section

namespace Hpl

structure WP.Target (n : Type → Type) [Monad n] (τ : Type) where
  wp : ∀ {β : Type}, n β → τ → (β → τ → Prop) → Prop
  pure : ∀ {β : Type} {b : β} {c : τ} {K : β → τ → Prop}, K b c → wp (Pure.pure b) c K
  bind : ∀ {β γ : Type} {y : n β} {g : β → n γ} {c : τ} {K : γ → τ → Prop},
    wp y c (fun b c1 => wp (g b) c1 K) → wp (y >>= g) c K
  mono : ∀ {β : Type} {y : n β} {c : τ} {K K' : β → τ → Prop}, wp y c K → (∀ b c1, K b c1 → K' b c1) → wp y c K'

def WP.Target.run {τ ε : Type} : WP.Target (StateT τ (Except ε)) τ where
  wp y c K := ∃ b c1, y.run c = .ok (b, c1) ∧ K b c1
  pure h := ⟨_, _, rfl, h⟩
  bind := fun ⟨_, _, e1, _, _, e2, hd⟩ => ⟨_, _, by simp only [StateT.run_bind, e1]; exact e2, hd⟩
  mono := fun ⟨b, c1, e, hk⟩ hkk => ⟨b, c1, e, hkk _ _ hk⟩

def WP.Target.const {τ ε : Type} : WP.Target (StateT τ (Except ε)) Unit where
  wp y _ K := ∃ b, (∀ c, y.run c = .ok (b, c)) ∧ K b ()
  pure h := ⟨_, fun _ => rfl, h⟩
  bind := fun ⟨_, e1, _, e2, hk⟩ => ⟨_, fun c => by simp only [StateT.run_bind, e1]; exact e2 c, hk⟩
  mono := fun ⟨b, e, hk⟩ hkk => ⟨b, e, hkk _ _ hk⟩

def WP.Target.id : WP.Target Id Unit where
  wp y _ K := K y.run ()
  pure h := h
  bind h := h
  mono h hk := hk _ _ h

def WP.Sim {n : Type → Type} [Monad n] {σ τ ε α β : Type} (T : WP.Target n τ) (Q : α → σ → β → τ → Prop) (s : σ) (c : τ)
    (x : StateT σ (Except ε) α) (y : n β) : Prop :=
  ∀ a s1, x.run s = .ok (a, s1) → T.wp y c (Q a s1)

namespace WP.Sim
variable {n : Type → Type} [Monad n] {σ τ ε α β γ δ : Type} {T : WP.Target n τ} {s : σ} {c : τ}
  {P : α → σ → β → τ → Prop} {Q : γ → σ → δ → τ → Prop}

end WP.Sim

structure WP.World (σ τ I : Type) (le : I → I → Prop) where
  inv : I → σ → τ → Prop
  step : I → σ → τ → I → σ → τ → Prop
  refl : ∀ {i s c}, inv i s c → step i s c i s c
  trans : ∀ {i s c j s1 c1 k s2 c2}, step i s c j s1 c1 → step j s1 c1 k s2 c2 → step i s c k s2 c2
  pre : ∀ {i s c j s1 c1}, inv i s c → step i s c j s1 c1 → inv j s1 c1
  grows : ∀ {i s c j s1 c1}, inv i s c → step i s c j s1 c1 → le i j
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k

def WP.World.R {σ τ I ε : Type} {le : I → I → Prop} {n : Type → Type} [Monad n] (W : WP.World σ τ I le) (T : WP.Target n τ)
    {α β : Type} (i : I) (Q : I → α → β → Prop) (x : StateT σ (Except ε) α) (y : n β) : Prop :=
  ∀ s c, W.inv i s c → WP.Sim T (fun a s1 b c1 => ∃ j, W.step i s c j s1 c1 ∧ Q j a b) s c x y

def WP.World.frozen (σ : Type) : WP.World σ Unit Unit fun _ _ => True where
  inv _ _ _ := True
  step _ s _ _ s1 _ := s1 = s
  refl _ := rfl
  trans h1 h2 := h2.trans h1
  pre _ _ := trivial
  grows _ _ := trivial
  le_refl _ := trivial
  le_trans _ _ := trivial

def WP.Fuel {τ ε β : Type} (steps : τ → Nat) (rel : Nat → Nat → Prop) (Bug : ε → Prop) (a N s0 s1 : Nat)
    (y : Nat → StateT τ (Except ε) β) (c : τ) (K : β → τ → Prop) : Prop :=
  ∀ n, N ≤ n → ∀ j, rel (s0 + a + j) (steps c) →
    (∃ b c', y n c = .ok (b, c') ∧ K b c' ∧ rel (s1 + j) (steps c')) ∨ ∃ e, y n c = .error e ∧ Bug e

namespace WP.Fuel
variable {τ ε β γ : Type} {steps : τ → Nat} {rel : Nat → Nat → Prop} {Bug : ε → Prop} {a N s0 s1 : Nat}
  {y : Nat → StateT τ (Except ε) β} {c : τ} {K : β → τ → Prop}

end WP.Fuel

end Hpl
