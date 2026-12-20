import Std.Data.HashMap
open Std (HashMap)

inductive Code where
  | lett (x : Nat) (e : List Nat) (k : Code)
  | jp (j : Nat) (ps : List Nat) (b k : Code)
  | jmp (j : Nat) (xs : List Nat)
  | cases (x : Nat) (alts : List (Nat × Code)) (d : Option Code)
  | ret (x : Nat)
  | dec (x : Nat) (k : Code)
  deriving Inhabited

inductive F (α : Type) where
  | lett (x : Nat) (e : List Nat) (k : α)
  | jp (j : Nat) (ps : List Nat) (b k : α)
  | jmp (j : Nat) (xs : List Nat)
  | cases (x : Nat) (alts : List (Nat × α)) (d : Option α)
  | ret (x : Nat)
  | dec (x : Nat) (k : α)

mutual
@[specialize] def walk {ρ γ : Type} (s : ρ → Code → F (ρ → γ) → γ) (r : ρ) : Code → γ
  | c@(.lett x e k) => inline (s r c (.lett x e (walk s · k)))
  | c@(.jp j ps b k) => inline (s r c (.jp j ps (walk s · b) (walk s · k)))
  | c@(.jmp j xs) => inline (s r c (.jmp j xs))
  | c@(.cases x alts d) => inline (s r c (.cases x (walkAlts s alts) (walkDflt s d)))
  | c@(.ret x) => inline (s r c (.ret x))
  | c@(.dec x k) => inline (s r c (.dec x (walk s · k)))
@[specialize] def walkAlts {ρ γ : Type} (s : ρ → Code → F (ρ → γ) → γ) : List (Nat × Code) → List (Nat × (ρ → γ))
  | [] => []
  | (n, a) :: as => (n, (walk s · a)) :: walkAlts s as
@[specialize] def walkDflt {ρ γ : Type} (s : ρ → Code → F (ρ → γ) → γ) : Option Code → Option (ρ → γ)
  | none => none
  | some a => some (walk s · a)
end

structure Jp where
  j : Nat
  ps : List Nat
  body : Code
  k : Code

abbrev Run (m : Type → Type) (D J β : Type) := D → Option J → m (β × Option J)

structure Analysis (m : Type → Type) (D J β : Type) where
  node : D → Code → F (D → m β) → m β
  jump : D → Nat → List Nat → Option J → m (Option J × β)
  jp : D → Jp → Run m D J β → Run m D J β → m β

namespace Analysis

variable {m : Type → Type} [Monad m] {D J β : Type} [MonadStateOf (HashMap Nat J) m]

@[inline] def put (j : Nat) (e : Option J) : m Unit :=
  modifyThe (HashMap Nat J) fun t => match e with
    | some v => t.insert j v
    | none => t.erase j

@[inline] def entry (j : Nat) : m (Option J) := return (← getThe (HashMap Nat J))[j]?

@[specialize] def run (A : Analysis m D J β) (d : D) (c : Code) : m β :=
  walk (fun d c fc => match c, fc with
    | .jp j ps b0 k0, .jp _ _ b k => do
      let saved ← entry (J := J) j
      let within (g : D → m β) (d : D) (e : Option J) : m (β × Option J) := do
        put j e
        let r ← g d
        return (r, ← entry (J := J) j)
      let r ← A.jp d ⟨j, ps, b0, k0⟩ (within k) (within b)
      put j saved
      return r
    | _, .jmp j xs => do
      let (e, r) ← A.jump d j xs (← entry (J := J) j)
      put j e
      return r
    | c, fc => A.node d c fc) d c

@[inline] def back (entry : Jp → β → J) : D → Jp → Run m D J β → Run m D J β → m β := fun d p k b => do
  let (rb, _) ← b d none
  return (← k d (some (entry p rb))).1

end Analysis
