import Leaner.Annot
def gen (n : Nat) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  let mut x : UInt64 := 88172645463325252
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    a := a.push x
  return a

@[noinline] def kernel (xs : @& Array UInt64) (r : UInt64) : UInt64 :=
  ((xs.filter (fun x => x % 3 != r % 3)).map (fun x => x * x + r)).foldl (· + ·) 0

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000000
  let xs := gen n
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for r in [0:20] do
    acc := acc + kernel xs r.toUInt64
  let t1 ← IO.monoNanosNow
  IO.println s!"{acc} {t1 - t0}"
  return 0
