module

public import Hpl.Sem.WP
public import Hpl.Specs.Lib.Forall2

@[expose] public section

namespace Hpl

universe u

macro "wp_allowed" : tactic => `(tactic| first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩ | exact fun h => h)

variable {ι : Type u} {ε σ α β γ : Type} {A A' : ε → Prop} {s s' : σ} {P Q : α → σ → Prop}
  {m : Type → Type} [Monad m] {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v]

structure WP.IxClosed2 (m n : Type → Type) [Monad m] [Monad n] (I : Type) (le : I → I → Prop)
    (r : ∀ {α β : Type}, I → (I → α → β → Prop) → m α → n β → Prop) : Prop where
  pure {α β : Type} {Q : I → α → β → Prop} {i : I} {a : α} {b : β} : Q i a b → r i Q (Pure.pure a) (Pure.pure b)
  bind {α β γ δ : Type} {P : I → α → β → Prop} {Q : I → γ → δ → Prop} {i : I} {x : m α} {y : n β} {f : α → m γ}
    {g : β → n δ} : r i P x y → (∀ j a b, le i j → P j a b → r j Q (f a) (g b)) → r i Q (x >>= f) (y >>= g)
  refl (i : I) : le i i
  trans {i j k : I} : le i j → le j k → le i k

section IxClosed2
variable {m n : Type → Type} [Monad m] [Monad n] {I : Type} {le : I → I → Prop}
  {r : ∀ {α β : Type}, I → (I → α → β → Prop) → m α → n β → Prop} {κ : Type u} {β' δ : Type}

end IxClosed2

structure WP.PostClosed2 (m n : Type → Type) [Monad m] [Monad n] (r : ∀ {α : Type}, (α → Prop) → m α → n α → Prop) :
    Prop where
  pure {α : Type} {P : α → Prop} {a : α} : P a → r P (Pure.pure a : m α) (Pure.pure a)
  bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : m α} {x' : n α} {g : α → m β} {g' : α → n β} :
    r P x x' → (∀ a, P a → r Q (g a) (g' a)) → r Q (x >>= g) (x' >>= g')

def WP.Lift {m n : Type → Type} [Monad m] [Monad n] (r : ∀ {γ : Type}, (γ → Prop) → m γ → n γ → Prop) {α β : Type}
    (_ : Unit) (Q : Unit → α → β → Prop) (x : m α) (y : n β) : Prop :=
  ∀ (γ : Type) (P : γ → Prop) (k : α → m γ) (k' : β → n γ), (∀ a b, Q () a b → r P (k a) (k' b)) → r P (x >>= k) (y >>= k')

section Lift
variable {m n : Type → Type} [Monad m] [Monad n] {r : ∀ {α : Type}, (α → Prop) → m α → n α → Prop} {κ : Type u}

end Lift

structure WP.Closed2 (m n : Type → Type) [Monad m] [Monad n] (r : ∀ {α : Type}, m α → n α → Prop) : Prop where
  pure {α : Type} (a : α) : r (Pure.pure a : m α) (Pure.pure a)
  bind {α β : Type} {x : m α} {x' : n α} {g : α → m β} {g' : α → n β} :
    r x x' → (∀ a, r (g a) (g' a)) → r (x >>= g) (x' >>= g')

section Closed2
variable {m n : Type → Type} [Monad m] [Monad n] {r : ∀ {α : Type}, m α → n α → Prop} {κ : Type u} {ρ : Type}

section At
variable {q : ∀ {α : Type}, m α → ReaderT ρ n α → Prop}

end At

end Closed2

section PostAt
variable {m n : Type → Type} [Monad m] [Monad n] {ρ : Type}

end PostAt

structure WP.PostClosed (m : Type → Type) [Monad m] (P : ∀ {α : Type}, (α → Prop) → m α → Prop) : Prop where
  pure {α : Type} {Q : α → Prop} {a : α} : Q a → P Q (Pure.pure a : m α)
  bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : m α} {g : α → m β} : P Q x → (∀ a, Q a → P R (g a)) → P R (x >>= g)

section PostClosed
variable {m : Type → Type} [Monad m] {P : ∀ {α : Type}, (α → Prop) → m α → Prop}

end PostClosed

structure WP.Closed (m : Type → Type) [Monad m] (P : ∀ {α : Type}, m α → Prop) : Prop where
  pure {α : Type} (a : α) : P (Pure.pure a : m α)
  bind {α β : Type} {x : m α} {g : α → m β} : P x → (∀ a, P (g a)) → P (x >>= g)

section Closed
variable {n : Type → Type} [Monad n] {P : ∀ {α : Type}, n α → Prop}

end Closed

section Families

end Families

section Step
variable {R R' : σ → σ → Prop} {τ υ : Type} {f : σ → τ}

instance WP.Step.refl_eq : Std.Refl (fun s s' : σ => f s' = f s) := ⟨fun _ => rfl⟩

instance WP.Step.trans_eq : Trans (fun s s' : σ => f s' = f s) (fun s s' : σ => f s' = f s) (fun s s' : σ => f s' = f s) :=
  ⟨fun h1 h2 => h2.trans h1⟩

instance WP.Step.refl_imp {I : σ → Prop} : Std.Refl (fun s s' : σ => I s → I s') := ⟨fun _ h => h⟩

instance WP.Step.trans_imp {I : σ → Prop} :
    Trans (fun s s' : σ => I s → I s') (fun s s' : σ => I s → I s') (fun s s' : σ => I s → I s') :=
  ⟨fun h1 h2 h => h2 (h1 h)⟩

end Step

section Ans
variable {P' : α → Prop} {R : β → Prop}

end Ans

section Iterate
variable {m n : Type → Type} [Monad m] [Monad n] {I : Type} {le : I → I → Prop}
  {r : ∀ {α β : Type}, I → (I → α → β → Prop) → m α → n β → Prop} {β' γ' δ δ' : Type}

end Iterate

end Hpl
