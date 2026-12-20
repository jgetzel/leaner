import Leaner.Annot

@[noinline] def bump (xs : unique (Array UInt64)) (i : Nat) : unique (Array UInt64) := xs.set! i (xs[i]! + 1)

@[noinline] def fill (xs : Array UInt64) (v : UInt64) : Array UInt64 := Id.run do
  let mut a := xs
  for i in [0:a.size] do a := a.set! i (v + i.toUInt64)
  return a

structure Tab where
  keys : Array UInt64
  vals : Array UInt64
  n : Nat

@[noinline] def Tab.put (t : Tab) (i : Nat) (v : UInt64) : Tab := { t with vals := t.vals.set! i v, n := t.n + 1 }
