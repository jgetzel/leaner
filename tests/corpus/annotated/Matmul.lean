import Leaner.Annot
@[noinline] def fill (n : Nat) (seed : Nat) : unique FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity (n * n)
  for i in [0:n*n] do
    a := a.push (((i * 7 + seed) % 13).toFloat / 8.0)
  return a

@[noinline] def matmul (n : Nat) (a b : @& FloatArray) : unique FloatArray := Id.run do
  let mut c := (List.replicate (n * n) 0.0).foldl FloatArray.push (FloatArray.emptyWithCapacity (n * n))
  for i in [0:n] do
    for k in [0:n] do
      let aik := a[i * n + k]!
      for j in [0:n] do
        c := c.set! (i * n + j) (c[i * n + j]! + aik * b[k * n + j]!)
  return c

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 512
  let a := fill n (n + 1)
  let b := fill n (n + 2)
  let t0 ← IO.monoNanosNow
  let c := matmul n a b
  let mut sum := 0.0
  for i in [0:n*n] do
    sum := sum + c[i]!
  let t1 ← IO.monoNanosNow
  IO.println s!"{sum.toBits} {t1 - t0}"
  return 0
