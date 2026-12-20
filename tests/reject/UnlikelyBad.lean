import Leaner.Annot.Hint
import Leaner.Annot.Expect

@[unlikely, noinline] def negate (b : Bool) : Bool := !b

@[expect fail "is not the identity on a scalar"]
def main (args : List String) : IO Unit := IO.println s!"{if negate (args.length == 3) then 1 else 2}"
