import Leaner.Annot.Expect

@[expect decl] def nearCount (d : Int) (logs : Array (Int × Float)) : Nat := Id.run do
  let mut n := 0
  for (d1, _) in logs do
    if (d - d1).natAbs ≤ 14 then n := n + 1
  return n

@[expect decl] def nearSum (d : Int) (logs : Array (Int × Float)) : Float := Id.run do
  let mut s := 0.0
  for (d1, k) in logs do
    if (d - d1).natAbs ≤ 14 then s := s + k
  return s

@[expect run,
  oracle "^oracle\tsummary\t.*\tfailures=0\t"]
def main : IO Unit := do
  let logs : Array (Int × Float) := #[(3, 1.0), (2 ^ 64 + 1, 2.0), (-(2 ^ 70), 4.0), (2 ^ 62, 8.0), (-(2 ^ 31) - 1, 16.0)]
  for d in [(0 : Int), 2 ^ 64, -(2 ^ 70) + 5, 2 ^ 62 - 3, -(2 ^ 31)] do
    IO.println s!"{nearCount d logs} {nearSum d logs}"
