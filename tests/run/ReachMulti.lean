def step (a : Array Nat) (i : Nat) : Array Nat := a.set! (i % a.size) (a[i % a.size]! + i)

def loop (n : Nat) (a : Array Nat) (acc : Int) : Array Nat × Int :=
  match n with
  | 0 => (a, acc)
  | n+1 => loop n (step a n) ((acc * 3 - n) % 1000007)

def bytes (n : Nat) (b : ByteArray) : ByteArray :=
  match n with
  | 0 => b
  | n+1 => bytes n (b.push n.toUInt8)

def mk (n : Nat) (a : Array Nat) : Array Nat := match n with
  | 0 => a
  | n+1 => mk n (a.push n)

def main : IO Unit := do
  let (a, s) := loop 1000000 (mk 64 #[]) 1
  IO.println s!"{a.foldl (· + ·) 0} {s % 1000007} {(bytes 100000 ByteArray.empty).size}"
