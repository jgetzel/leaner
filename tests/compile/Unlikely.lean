import Leaner.Annot.Hint
import Leaner.Annot.Expect

@[unlikely, noinline] def rare (b : Bool) : Bool := b

@[expect decl,
  c "^ *switch \\(__builtin_expect\\(x_[0-9]+, 0\\)\\) \\{$"]
def pick (n : Nat) : Nat := if rare (n == 3) then n * 7 else n + 1

@[expect run]
def main (args : List String) : IO Unit := do
  let n := args.length
  IO.println s!"{pick n} {pick 3} {pick 4}"
