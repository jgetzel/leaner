def pushTwice (s : Array Nat) : Array Nat × Array Nat := (s.push 1, s)

def main : IO Unit := IO.println (pushTwice #[0]).1
