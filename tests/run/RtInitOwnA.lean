import Std.Data.HashMap

initialize counter : IO.Ref Nat ← IO.mkRef 41

def mkTable (n : Nat) : Std.HashMap Nat String := Id.run do
  let mut m : Std.HashMap Nat String := {}
  for i in [0:n] do m := m.insert i (toString (i * i))
  return m
