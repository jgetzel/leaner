import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect

@[noinline, no_alloc, expect fail "error\\[no_alloc\\.bignum\\] pick@" "is a big number object on a 64-bit target", flags "--runtime" "hpl" "-Z" "allow-rt"] def pick (b : Bool) : Nat := if b then 18446744073709551616 else 1

def main (args : List String) : IO Unit := IO.println (pick (args.length > 0))
