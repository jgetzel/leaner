import tests.run.XModLib

def runB (n : Nat) : UInt64 := Id.run do
  let mut m : FlatU64 := FlatU64.empty
  let mut s : UInt64 := n.toUInt64 + 1
  for i in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let k := (s >>> 40) &&& 0xFFFFF
    m := m.insert k (m.getD k 0 + i.toUInt64)
    if i % 4 == 3 then
      m := m.erase k
  return m.fold (fun a k v => a + k * 31 + v) 0 * 1000003 + m.size.toUInt64
