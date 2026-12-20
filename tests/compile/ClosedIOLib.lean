initialize counter : IO.Ref Nat ← IO.mkRef 0

def tick : IO Nat := counter.modifyGet fun n => (n + 1, n + 1)

def twice (k : Nat) : IO Nat := do
  let a ← tick
  let b ← tick
  return a * 10 + b + k

structure Seeds (S : Array Nat) (base : Nat) where
  xs : Array Nat
  ys : List Nat

def Seeds.empty (S : Array Nat) (base : Nat) : Seeds S base := ⟨#[], []⟩

def grow (S : Array Nat) (k : Nat) : Seeds S 0 := Id.run do
  let mut s := Seeds.empty S 0
  for i in [0:k] do
    s := { s with xs := s.xs.push i, ys := i :: s.ys }
  return s
