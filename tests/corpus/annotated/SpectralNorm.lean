import Leaner.Annot
def evalA (i j : Nat) : Float :=
  1.0 / (((i + j) * (i + j + 1) / 2 + i + 1).toFloat)

@[noinline] def mulAv (n : Nat) (v : @& FloatArray) : unique FloatArray := Id.run do
  let mut r := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    let mut s := 0.0
    for j in [0:n] do
      s := s + evalA i j * v[j]!
    r := r.push s
  return r

@[noinline] def mulAtv (n : Nat) (v : @& FloatArray) : unique FloatArray := Id.run do
  let mut r := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    let mut s := 0.0
    for j in [0:n] do
      s := s + evalA j i * v[j]!
    r := r.push s
  return r

@[noinline] def mulAtAv (n : Nat) (v : @& FloatArray) : unique FloatArray := mulAtv n (mulAv n v)

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let t0 ← IO.monoNanosNow
  let mut u := (List.replicate n 1.0).foldl FloatArray.push (FloatArray.emptyWithCapacity n)
  let mut v := u
  for _ in [0:10] do
    v := mulAtAv n u
    u := mulAtAv n v
  let mut vbv := 0.0
  let mut vv := 0.0
  for i in [0:n] do
    vbv := vbv + u[i]! * v[i]!
    vv := vv + v[i]! * v[i]!
  let r := Float.sqrt (vbv / vv)
  let t1 ← IO.monoNanosNow
  IO.println s!"{r.toBits} {t1 - t0}"
  return 0
