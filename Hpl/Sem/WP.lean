module

public section

namespace Hpl

def WP.Res {ε σ α : Type} (A : ε → Prop) (Q : α → σ → Prop) : Except ε (α × σ) → Prop
  | .ok (a, s) => Q a s
  | .error e => A e

class WP.View (m : Type → Type) [Monad m] (ε : outParam Type) (v : outParam (∀ {β : Type}, m β → Except ε β)) : Prop where
  pure {β : Type} (b : β) : v (Pure.pure b : m β) = .ok b
  bind {β γ : Type} (x : m β) (f : β → m γ) : v (x >>= f) = (v x).bind fun b => v (f b)

instance WP.View.except {ε : Type} : WP.View (Except ε) ε (fun x => x) where
  pure _ := rfl
  bind x _ := by cases x <;> rfl

instance WP.View.id : WP.View Id Empty (fun x => .ok (Id.run x)) where
  pure _ := rfl
  bind _ _ := rfl

def WP {m : Type → Type} [Monad m] {ε : Type} {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v] {σ α : Type}
    (A : ε → Prop) (x : StateT σ m α) (s : σ) (Q : α → σ → Prop) : Prop :=
  WP.Res A Q (v (x s))

def WP.Step {m : Type → Type} [Monad m] {ε : Type} {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v] {σ α : Type}
    (R : σ → σ → Prop) (x : StateT σ m α) : Prop :=
  ∀ s, WP (fun _ => True) x s fun _ s' => R s s'

abbrev WP.Keeps {m : Type → Type} [Monad m] {ε : Type} {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v] {σ τ α : Type}
    (f : σ → τ) (x : StateT σ m α) : Prop :=
  WP.Step (fun s s' => f s' = f s) x

abbrev WP.Pres {m : Type → Type} [Monad m] {ε : Type} {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v] {σ α : Type}
    (x : StateT σ m α) : Prop :=
  WP.Step (fun s s' : σ => s' = s) x

def WP.Ans {m : Type → Type} [Monad m] {ε : Type} {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v] {σ α : Type}
    (P : α → Prop) (x : StateT σ m α) : Prop :=
  ∀ s, WP (fun _ => True) x s fun a _ => P a

end Hpl
