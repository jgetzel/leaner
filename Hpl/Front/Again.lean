module

public import Hpl.Front.IRUtil

public section

namespace Hpl

structure Code.Measure where
  key : Code → Nat
  key_le : ∀ c a, a ∈ c.out.children → key a ≤ key c

namespace Code.Measure

@[expose] def Lt (M : Code.Measure) (a c : Code) : Prop :=
  Prod.Lex (· < ·) (· < ·) (M.key a, a.nodeCount) (M.key c, c.nodeCount)

abbrev Below (M : Code.Measure) (c : Code) : Type := {a : Code // M.Lt a c}

theorem nodeCount_child {c a : Code} (h : a ∈ c.out.children) : a.nodeCount < c.nodeCount := by
  cases c with
  | «let» x t ct e k =>
    simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; rw [Code.nodeCount_let]; omega
  | jp j ps jc b k =>
    simp only [Code.out, Code.F.children, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [Code.nodeCount_jp]; rcases h with rfl | rfl <;> omega
  | jmp => simp [Code.out, Code.F.children] at h
  | cases x alts d =>
    simp only [Code.out, Code.F.children, List.mem_append, List.mem_map] at h
    rcases h with ⟨p, hp, rfl⟩ | h
    · exact Code.nodeCount_lt_alt hp
    · exact Code.nodeCount_lt_dflt' (Option.mem_toList.1 h ▸ rfl)
  | ret => simp [Code.out, Code.F.children] at h
  | unreachable => simp [Code.out, Code.F.children] at h
  | inc x n k =>
    simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; rw [Code.nodeCount_inc]; omega
  | dec x k =>
    simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; rw [Code.nodeCount_dec]; omega

theorem child (M : Code.Measure) {c a : Code} (h : a ∈ c.out.children) : M.Lt a c := by
  rcases Nat.lt_or_eq_of_le (M.key_le c a h) with hk | hk
  · exact .left _ _ hk
  · simp only [Lt, hk]; exact .right _ (nodeCount_child h)

def out (M : Code.Measure) : (c : Code) → Code.F (M.Below c)
  | .let x t ct e k => .let x t ct e ⟨k, M.child (by simp [Code.out, Code.F.children])⟩
  | .jp j ps jc b k => .jp j ps jc ⟨b, M.child (by simp [Code.out, Code.F.children])⟩ ⟨k, M.child (by simp [Code.out, Code.F.children])⟩
  | .jmp j xs => .jmp j xs
  | .cases x alts d =>
    .cases x (alts.attach.map fun ⟨p, h⟩ => (p.1, ⟨p.2, M.child (by simp only [Code.out, Code.F.children, List.mem_append, List.mem_map]; exact .inl ⟨p, h, rfl⟩)⟩))
      (d.attach.map fun ⟨a, h⟩ => ⟨a, M.child (by simp only [Code.out, Code.F.children, List.mem_append]; exact .inr (Option.mem_toList.2 h))⟩)
  | .ret x => .ret x
  | .unreachable => .unreachable
  | .inc x n k => .inc x n ⟨k, M.child (by simp [Code.out, Code.F.children])⟩
  | .dec x k => .dec x ⟨k, M.child (by simp [Code.out, Code.F.children])⟩

@[expose] def size : Code.Measure where
  key _ := 0
  key_le _ _ _ := Nat.le_refl 0

theorem collect_le_child {α : Type} (f : Code → List α) {c a : Code} (h : a ∈ c.out.children) :
    (a.collect f).length ≤ (c.collect f).length := by
  cases c with
  | «let» => simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; exact Code.collect_le_let
  | jp =>
    simp only [Code.out, Code.F.children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Code.collect_le_jp_body
    · exact Code.collect_le_jp_cont
  | jmp => simp [Code.out, Code.F.children] at h
  | cases x alts d =>
    simp only [Code.out, Code.F.children, List.mem_append, List.mem_map] at h
    rcases h with ⟨p, hp, rfl⟩ | h
    · exact Code.collect_le_alt hp
    · exact Code.collect_le_dflt (Option.mem_toList.1 h ▸ rfl)
  | ret => simp [Code.out, Code.F.children] at h
  | unreachable => simp [Code.out, Code.F.children] at h
  | inc => simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; exact Code.collect_le_inc
  | dec => simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; exact Code.collect_le_dec

@[expose] def collect {α : Type} (f : Code → List α) : Code.Measure where
  key c := (c.collect f).length
  key_le _ _ h := collect_le_child f h

@[expose] def calls : Code.Measure where
  key c := c.calls.length
  key_le _ _ h := collect_le_child _ h

@[inline] def descend {m : Type → Type} [Monad m] {ρ : Type} (M : Code.Measure) (sc : Code.Scope ρ) (r : ρ) (c : Code)
    (rec : ρ → M.Below c → m Code) : m Code :=
  Code.F.embed <$> (((M.out c).map fun a r => rec r a).enter sc r).seq

end Code.Measure

@[specialize] def Code.rewriteAgain {ρ β : Type} (M : Code.Measure) (step : ρ → (c : Code) → (ρ → M.Below c → β) → β) (r : ρ) (c : Code) : β :=
  step r c fun r' a => Code.rewriteAgain M step r' a.1
termination_by (M.key c, c.nodeCount)
decreasing_by exact a.2

end Hpl
