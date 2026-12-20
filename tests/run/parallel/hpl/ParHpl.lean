import LeanerPar

def fill (n seed : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity (n * n)
  for i in [0:n*n] do
    a := a.push (((i * 7 + seed) % 13).toFloat / 8.0)
  return a

def mmRow (n : Nat) (a b : FloatArray) (i : Nat) (row : FloatArray) : FloatArray := Id.run do
  let mut c := row
  for k in [0:n] do
    let aik := a[i * n + k]!
    for j in [0:n] do
      c := c.set! j (c[j]! + aik * b[k * n + j]!)
  return c

def heavyGo : Nat → Float → Float
  | 0, x => x
  | k + 1, x => heavyGo k (x * 1.0000001 + 0.5 / (1.0 + x * x))

def heavy (x : Float) : Float := heavyGo 64 x

@[noinline] def matmul (n : Nat) (a b : FloatArray) : FloatArray :=
  (FloatArray.emptyWithCapacity (n * n) |> fun z => (List.replicate (n * n) 0.0).foldl FloatArray.push z).parRows n (mmRow n a b)

@[noinline] def mapHeavy (a : FloatArray) : FloatArray := a.parMap heavy

def main (args : List String) : IO UInt32 := do
  let kind := args.head!
  if kind == "matmul" then
    let n := (args[1]?.bind String.toNat?).getD 512
    let a := fill n (n + 1)
    let b := fill n (n + 2)
    let t0 ← IO.monoNanosNow
    let c := matmul n a b
    let mut sum := 0.0
    for i in [0:n*n] do
      sum := sum + c[i]!
    let t1 ← IO.monoNanosNow
    IO.println s!"{sum.toBits} {t1 - t0}"
  else
    let n := (args[1]?.bind String.toNat?).getD 1048576
    let mut a := FloatArray.emptyWithCapacity n
    for i in [0:n] do
      a := a.push (((i * 7) % 13).toFloat / 8.0)
    let t0 ← IO.monoNanosNow
    let c := mapHeavy a
    let mut sum := 0.0
    for i in [0:n] do
      sum := sum + c[i]!
    let t1 ← IO.monoNanosNow
    IO.println s!"{sum.toBits} {t1 - t0}"
  return 0
