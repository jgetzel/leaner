def mkXs (k s : Nat) : Array Nat := (Array.range k).map (· + s)
def sumXs (xs : Array Nat) : Nat := xs.foldl (· + ·) 0

@[noinline] def eachRow {τ : Type} (n : Nat) (emit : τ → Nat → Except String τ) (init : τ) : Except String τ := do
  let mut st := init
  for i in [0:n] do
    st ← emit st i
  return st

@[noinline] def driveRows {σ : Type} (n : Nat) (init : σ) (put : σ → (Unit → Except String Nat) → Except String σ) : Except String σ :=
  eachRow n (fun st i => put st (fun _ => pure i)) init

@[noinline] def foldRows {σ : Type} (off : Nat) (emit : σ → Nat → Except String σ) (init : σ) (n : Nat) : Except String σ := do
  let take (st : σ × Nat) (row : Unit → Except String Nat) : Except String (σ × Nat) := do
    if st.2 < off then return (st.1, st.2 + 1)
    return (← emit st.1 (← row ()), st.2 + 1)
  return (← driveRows n (init, 0) take).1

inductive Frame (α : Type) where
  | entry (a : α) (i : Nat)
  | nested (frame : Frame α)

@[noinline] def applyFrame {α : Type} (f : α → Nat → α) (frame : Frame α) : α :=
  match frame with
  | .entry a i => f a i
  | .nested t => applyFrame f t
