import tests.compile.PassCacheLib

def walk (n : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 7
  let mut a : Array UInt64 := #[]
  for _ in [0:n] do
    s := step s
    a := a.push (s >>> 33)
  return a.foldl (· + ·) 0

def main : IO Unit := IO.println s!"{walk 100000}"
