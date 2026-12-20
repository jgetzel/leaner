def gen (n : Nat) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  let mut x : UInt64 := 12345
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    a := a.push (x >>> 16)
  return a

partial def qsort (a : Array UInt64) (lo hi : Nat) : Array UInt64 :=
  if hi - lo < 2 then a else
  let p := a[hi - 1]!
  let (a, i) := Id.run do
    let mut a := a
    let mut i := lo
    for j in [lo:hi-1] do
      if a[j]! < p then
        a := a.swapIfInBounds i j
        i := i + 1
    return (a, i)
  let a := a.swapIfInBounds i (hi - 1)
  let a := qsort a lo i
  qsort a (i + 1) hi

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000000
  let a := gen n
  let t0 ← IO.monoNanosNow
  let a := qsort a 0 a.size
  let mut sum : UInt64 := 0
  for i in [0:a.size] do
    sum := sum + a[i]! * (i + 1).toUInt64
  let t1 ← IO.monoNanosNow
  IO.println s!"{sum} {t1 - t0}"
  return 0
