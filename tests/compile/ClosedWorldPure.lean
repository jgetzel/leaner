@[noinline] def squares (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := s + i * i
  return s

def main (args : List String) : IO UInt32 := return if squares (10 + args.length) == 285 then 0 else 1
