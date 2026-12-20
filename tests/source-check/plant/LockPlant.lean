structure Admitted where
  lean : Nat
  safe : Bool

def total (n : Nat) : Nat := n + 1

theorem capstone : ∀ (c : Nat), c + 0 = c := by intros; rfl

theorem kept : total 0 = total 0 := rfl
