import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc

@[noinline, no_alloc, expect decl] def fill (xs : unique (Array Nat)) (i : Nat) : unique (Array Nat) :=
  xs.set! i 7

@[noinline, expect decl] def both (xs : unique (Array UInt64)) (n : Nat) : unique (Array UInt64) × Nat :=
  (xs.push 1, n + 1)

@[noinline, expect decl] def second (n : Nat) (xs : Array UInt64) : Nat × unique (Array UInt64) :=
  (n, (copy xs).push 2)

@[noinline, expect decl] def mixed (a : @& Array UInt64) (b : unique (Array UInt64)) : unique (Array UInt64) :=
  b.push a.size.toUInt64

@[noinline, expect decl] def plain (x y : UInt64) : UInt64 := x * y + 1

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  hout " mode fill params=x_0:unique ret=unique no_alloc=true$" under "--report",
  hout " mode both params=x_0:unique ret=-\\(unique,-\\) " under "--report",
  hout " mode second params= ret=-\\(-,unique\\) " under "--report",
  hout " mode mixed params=x_0:borrow,x_1:unique " under "--report",
  hout " mode plain " under "--report" × 0,
  hout "unique|no_alloc=true" lib "twin" under "--report" × 0,
  hout "\"fn\":\"fill\",\"no_alloc\":true,\"params\":\\{\"x_0\":\"unique\"\\},\"pos\":\"[^\"]*Annot.lean:[0-9]*\",\"record\":\"mode\",\"ret\":\"unique\"" under "--report --json"]
def main (args : List String) : IO UInt32 := do
  let xs := Array.replicate (3 + args.length) 0
  IO.println s!"{fill xs 1} {(both #[5] 2)} {(second 1 #[]).2} {mixed #[1, 2] #[3]} {plain 3 4}"
  return 0
