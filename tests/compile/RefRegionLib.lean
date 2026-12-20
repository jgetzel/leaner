@[noinline] def fill (r : IO.Ref (Array Nat)) (n : Nat) : IO Unit := r.set (Array.range n)

@[noinline] def trade (r : IO.Ref (Array Nat)) (n : Nat) : IO (Array Nat) := r.swap (Array.range (n + 2))

@[noinline] def stash (r : IO.Ref (Array Nat)) (a : Array Nat) : IO Unit := r.set (a.push a.size)

@[noinline] def fresh (n : Nat) : IO (IO.Ref (Array Nat)) := IO.mkRef (Array.range n)

@[noinline] def twin (n : Nat) : IO (IO.Ref Nat × IO.Ref Nat) := do
  let r ← IO.mkRef n
  return (r, r)

@[noinline] def build (r : IO.Ref (Array Nat)) (f : Nat → Array Nat) (n : Nat) : IO Unit := r.set (f n)
