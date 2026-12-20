structure S where
  o : Option String
  k : Nat

@[noinline] def mkS (s : String) (k : Nat) : S := { o := if k % 2 == 0 then some (s ++ "x") else none, k }

def take (p : S) (acc : Array S) : Nat → Nat
  | 0 => match p.o with | some t => t.length | none => p.k
  | 1 => (acc.push p).size
  | j+2 => take p acc j + 1

@[noinline] def two (p : S) : Nat := take p #[] 2 + take p #[] 4

def main : IO Unit := do
  let mut acc := 0
  for i in [0:100] do
    acc := acc + two (mkS (toString i) i)
  IO.println acc
