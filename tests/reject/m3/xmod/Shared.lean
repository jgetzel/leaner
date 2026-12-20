import XUniqLib
@[noinline] def run (n : Nat) : IO Unit := do
  let a : Array UInt64 := Array.replicate n 1
  let b := fill a 10
  IO.println (a, b)
  let t : Tab := { keys := a, vals := a, n := 0 }
  let u := t.put 2 99
  let w := u.put 0 5
  IO.println (t.vals, u.vals, u.keys, w.vals, a, w.n)
  IO.println (fill (Array.replicate n 3) 20, ({ keys := #[1], vals := #[2, 3], n := 7 } : Tab).put 1 8 |>.vals)
def main : IO Unit := run 5
