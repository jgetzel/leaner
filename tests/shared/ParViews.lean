import LeanerPar

def gen0 (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity (n + 8)
  for i in [0:n] do a := a.push ((i % 37).toFloat / 8.0)
  return a

@[noinline] def update (a : FloatArray) (w : Nat) : FloatArray :=
  a.parRows w fun i r =>
    let j := i % w
    let s := r.set! j (r.get! j + 0.25)
    s.set! (j % s.size) (s.get! j + 1.0)

@[noinline] def point (a : FloatArray) (off w i : Nat) : FloatArray :=
  let r := LeanerPar.getRow a off w
  let s := r.set! 0 (r.get! i + 1.5)
  LeanerPar.setRow a off w (s.set! i 55.5)

@[noinline] def mapped (a : FloatArray) (w : Nat) : FloatArray :=
  a.parRows w fun i r => r.parMap (· + i.toFloat)

@[noinline] def grow (a : FloatArray) (w : Nat) : FloatArray :=
  a.parRows w fun i r => (r.push i.toFloat).set! 0 (r[0]! + 1.0)

@[noinline] def previous (a : FloatArray) (w : Nat) : FloatArray :=
  a.parRows w fun i r =>
    let s := r.set! 0 i.toFloat
    s.set! 1 (r[0]! + 0.5)

def accumulate (n : Nat) (b : FloatArray) (i : Nat) (r : FloatArray) : FloatArray := Id.run do
  let mut c := r
  for k in [0:n] do
    let s := (i + k).toFloat * 0.5
    for j in [0:n] do
      c := c.set! j (c[j]! + s * b[k * n + j]!)
  return c

@[noinline] def nested (a b : FloatArray) (w n : Nat) : FloatArray :=
  a.parRows w (accumulate n b)

@[noinline] def nestedGrow (a : FloatArray) (w : Nat) : FloatArray :=
  a.parRows w fun i r => accumulate 2 (gen0 4) i (r.push 1.0)

@[noinline] def keepBoth (a : FloatArray) (w : Nat) : FloatArray × FloatArray :=
  (update a w, a)

def digest (a : FloatArray) : UInt64 := Id.run do
  let mut x := a.size.toUInt64
  for i in [0:a.size] do x := x * 31 + a[i]!.toBits
  return x

def main : IO Unit := do
  for n in [0, 1, 5, 65, 32769] do
    for w in [0, 1, 2, 7, 32] do
      let (u, a) := keepBoth (gen0 n) w
      IO.println (digest (update (gen0 n) w), digest u, digest a, digest (mapped (gen0 n) w))
      IO.println (digest (grow (gen0 n) w), digest (previous (gen0 n) w))
  for n in [0, 1, 3, 8] do
    for w in [0, 1, n, n + 2] do
      for m in [w * n, w * n + 1, n * n] do
        IO.println (digest (nested (gen0 m) (gen0 (n * n + 3)) w n), digest (nestedGrow (gen0 m) w))
  for off in [0, 2, 6, 8, 2^70] do
    for w in [0, 1, 3, 8] do
      for i in [0, 1, 2, 4, 2^70] do
        IO.println (point (gen0 8) off w i).toList
