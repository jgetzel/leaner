import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect

@[noinline, no_alloc] def pick (b : Bool) : Nat := if b then 3000000000 else 1

@[noinline, no_alloc] def mul16 (a b : UInt16) : Nat := a.toNat * b.toNat

@[expect flags "--runtime" "hpl" "-Z" "allow-rt",
  herr "error\\[no_alloc\\.bignum\\] _hpl_natlit\\.«3000000000»" under "--target armv7-linux" fails,
  herr "error\\[no_alloc\\.bignum\\] mul16@" under "--target armv7-linux" fails]
def main (args : List String) : IO Unit := do
  IO.println (pick (args.length > 0))
  IO.println (mul16 (args.length.toUInt16 + 60000) 65535)
