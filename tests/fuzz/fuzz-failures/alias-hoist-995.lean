structure P where
  xs : Array UInt64
  n : Nat
structure Q where
  ps : Array P
  tag : String
  l : List UInt64

@[noinline] def f (x : Q) (k : UInt64) : String :=
  let v1 : Q := { x with l := k :: x.l }
  let v6 : Q := Id.run do
    let mut acc := v1
    for i in [0:(k % 3).toNat + 1] do
      acc := { acc with ps := acc.ps.modify 0 fun p => { p with xs := p.xs.set! 0 (k + i.toUInt64) } }
    return acc
  s!"{v6.ps.toList.map (·.xs)} {x.ps.toList.map (·.xs)}"

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  let q : Q := { ps := #[{ xs := #[z + 1, 2], n := 1 }], tag := "t", l := [z] }
  IO.println (f q (z + 5))
  IO.println s!"{q.ps.toList.map (·.xs)}"
