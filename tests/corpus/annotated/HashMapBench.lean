import Std.Data.HashMap
open Std

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 10000000
  let t0 ← IO.monoNanosNow
  let mut m : HashMap UInt64 UInt64 := {}
  let mut s : UInt64 := n.toUInt64 + 1
  for i in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let k := (s >>> 40) &&& 0xFFFFF
    m := m.insert k (m.getD k 0 + i.toUInt64)
    if i % 4 == 3 then
      m := m.erase k
  let mut sum : UInt64 := 0
  for (k, v) in m do
    sum := sum + k * 31 + v
  let t1 ← IO.monoNanosNow
  IO.println s!"{sum * 1000003 + m.size.toUInt64} {t1 - t0}"
  return 0
