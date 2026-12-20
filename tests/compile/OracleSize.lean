def pw (e : Nat) : Nat := (2 ^ e) % 7

def sh (s : Nat) : Nat := ((1 : Nat) <<< s) % 7

def cap (c : Nat) : Nat :=
  (FloatArray.emptyWithCapacity c).size + (ByteArray.emptyWithCapacity c).size + (Array.emptyWithCapacity c : Array Nat).size

def rep (n : Nat) : Nat := (Array.replicate n (3 : UInt64)).size

def sci (e : Nat) : Float := Float.ofScientific 12 true e

def main : IO Unit := do
  IO.println s!"{pw 10} {sh 10} {cap 10} {rep 10} {sci 3}"
