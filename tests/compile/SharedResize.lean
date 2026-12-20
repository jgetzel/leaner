import Leaner.Annot.Expect

structure Row where
  i : UInt64
  j : UInt64
  k : UInt8
  deriving Inhabited

@[noinline, expect emitted] def sumI (a : Array Row) : UInt64 :=
  a.foldl (fun x r => x * 33 + r.i) 0

@[noinline, expect emitted] def sumRow (a : Array Row) : UInt64 :=
  a.foldl (fun x r => x * 33 + r.i + 17 * r.j + 4093 * r.k.toUInt64) 0

@[noinline, expect emitted] def sumPair (a : Array (String × Nat)) : Nat :=
  a.foldl (fun x p => x * 33 + p.1.length + 17 * p.2) 0

@[noinline, expect emitted] def scalars (a : Array UInt64) (k : Nat) : UInt64 :=
  let b := (a.shrink k).push 555
  let c := a.pop
  let f (xs : Array UInt64) := xs.foldl (fun t i => 31 * t + i) 0
  f b + f c * 3 + f a * 5

@[noinline, expect emitted] def rows (a : Array Row) (k : Nat) : UInt64 :=
  let b := (a.shrink k).push ⟨100, 201, 77⟩
  let c := a.pop ++ b
  sumRow b + sumRow c * 3 + sumI c + sumRow a * 5

@[noinline, expect emitted] def trim (a : Array (String × Nat)) (k : Nat) : Nat :=
  let b := (a.shrink k).push ("last", k)
  let c := (a.push ("extra", k)).shrink k
  sumPair b + 3 * sumPair c + 17 * sumPair a

@[noinline, expect emitted] def pairs (a b : Array (String × Nat)) : Nat :=
  let c := a.push ("new", 22)
  let d := a ++ b
  let e := a.pop
  let f := a ++ a
  sumPair c + 7 * sumPair d + 17 * sumPair e + 13 * sumPair f + 11 * sumPair a

@[noinline, expect emitted] def small (a : Array (Nat × Nat)) : Nat :=
  let b := a.push (99, 77) ++ a
  let c := a ++ a
  let f (xs : Array (Nat × Nat)) := xs.foldl (fun x p => x * 31 + p.1 + 17 * p.2) 0
  f a + 3 * f b + 5 * f c

@[noinline, expect emitted] def marked (n : Nat) : Nat :=
  let a := (Array.replicate n ("marked", n)).markLinear
  sumPair (a.push ("more", n)) + sumPair a

@[noinline, expect emitted] def arrays (n cap : Nat) : IO Unit := do
  let mut a : Array UInt64 := Array.mkEmpty cap
  let mut b : Array Row := Array.mkEmpty cap
  let mut c : Array (String × Nat) := Array.mkEmpty cap
  for i in [0:n] do
    a := a.push (i.toUInt64 + 2)
    b := b.push ⟨i.toUInt64 + 2, i.toUInt64 * 11 + 7, i.toUInt8 + 9⟩
    c := c.push (s!"k{i}", 2^70 + i)
  for k in [0, 1, n / 2, n, n + 1, 2^70] do
    IO.println (scalars a k, rows b k, trim c k)
  IO.println (pairs c #[], pairs c (c.push ("tail", n)))
  IO.println (small (Array.replicate n (n, n+1)))

@[expect run, exec args "x",
  exec args "marked" env "LEAN_ABORT_ON_NONLINEAR=1" exit 1 stderr "markLinear. was used non-linearly",
  c "Array \\(Row\\), planar", c "Array \\(UInt64\\), contiguous",
  c "Array \\(Prod String Nat\\), strided",
  c "size_t n = 2\\*lean_unbox\\(k\\);", c "_cp\\(a, n, lean_array_capacity\\(a\\)",
  c "_cp\\(a, lean_unbox\\(k\\)", c "_cp\\(a, s, s \\+ m > lean_array_capacity\\(a\\)"]
def main (args : List String) : IO Unit := do
  if args == ["marked"] then
    IO.println (marked (5 + args.length))
    return
  for n in [0, 1, 9 + args.length] do
    arrays n n
    arrays n (n + 32)
