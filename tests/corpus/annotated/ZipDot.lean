import Leaner.Annot
@[noinline] def gen (n seed : Nat) : unique (Array Float) := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (((i * 7 + seed) % 13).toFloat / 8.0)
  return a

@[noinline] def kernel (xs ys : @& Array Float) (s : Float) : Float :=
  ((Array.zipWith (fun a b => a * b + s) xs ys).map (· * 0.5)).foldl (· + ·) 0

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000000
  let xs := gen n 1
  let ys := gen n 2
  let t0 ← IO.monoNanosNow
  let mut acc : Float := 0
  for r in [0:20] do
    acc := acc + kernel xs ys r.toFloat
  let t1 ← IO.monoNanosNow
  IO.println s!"{acc.toBits} {t1 - t0}"
  return 0
