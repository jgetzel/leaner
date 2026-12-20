import LeanerPar

structure Point where
  x : UInt64
  y : UInt64
  deriving Inhabited

@[noinline] def points (n cap : Nat) : Array Point := Id.run do
  let mut a := Array.emptyWithCapacity cap
  for i in [:n] do
    a := a.push (Point.mk i.toUInt64 (100 + i.toUInt64))
  return a

@[noinline] def shift (a : Array Point) : Array Point :=
  a.parMap fun p => { p with y := p.y + 1 }

@[noinline] def total (a : Array Point) : UInt64 :=
  a.foldl (fun s p => s + p.y) 0

def main (args : List String) : IO Unit := do
  let n := (args.headD "4").toNat!
  for cap in [n, n + 64] do
    let xs := points n cap
    let ys := shift xs
    IO.println (total xs, total ys, total (shift (points n cap)))
