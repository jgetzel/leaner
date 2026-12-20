import tests.run.XModLib

def run (n : Nat) : UInt64 := Id.run do
  let mut m : FlatU64 := FlatU64.empty
  let mut s : UInt64 := n.toUInt64 + 1
  for i in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let k := (s >>> 40) &&& 0xFFFFF
    m := m.insert k (m.getD k 0 + i.toUInt64)
    if i % 4 == 3 then
      m := m.erase k
  let sum := m.fold (fun a k v => a + k * 31 + v) 0
  return sum * 1000003 + m.size.toUInt64

@[noinline] def pushTwo (z : UInt8) : Nat :=
  let a := closedPush z
  let b := closedPush (z + 1)
  a.size * 10 + b.size

def main : IO Unit := do
  IO.println (run 20000)
  IO.println (run 200000)
  IO.println (pushTwo (← IO.getNumHeartbeats).toUInt8)
