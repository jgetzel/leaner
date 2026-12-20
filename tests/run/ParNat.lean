import LeanerPar

@[noinline] def shift (k : Nat) (xs : FloatArray) : FloatArray :=
  xs.parMap (fun x => x + ((k + x.toUInt64.toNat) % 1000).toFloat)

def main : IO Unit := do
  let mut a := FloatArray.emptyWithCapacity 20000
  for i in [0:20000] do
    a := a.push ((i % 37).toFloat)
  let k := 2 ^ 100 + 12345
  let mut b := a
  for _ in [0:20] do
    b := shift k b
  let mut s := 0.0
  for i in [0:b.size] do
    s := s + b[i]!
  IO.println s!"{b.size} {s} {k}"
