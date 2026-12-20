import Leaner.Annot.Expect

@[noinline, expect emitted,
  explain "acc" "dg._hpl_acc" "calls=1" "String.append"]
def dg (n : Nat) (s : String) : String :=
  if n < 10 then s else (dg (n / 10) s).push (Char.ofNat (48 + n % 10))

@[expect run, exec args "12345"]
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 12345
  IO.println (dg n "x")
