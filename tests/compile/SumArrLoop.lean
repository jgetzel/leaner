import Leaner.Annot.Expect
@[noinline] def fill (n : Nat) (a : Array UInt64) (r : IO.Ref (Option (Array UInt64))) : IO Unit := do
  for i in [0:n] do
    r.set (if i % 2 == 0 then some a else none)

@[expect herr "note: [^ ]*fill[^ ]*: x_[0-9]+: box Option \\(Array UInt64\\) for an argument of \\`ST.Prim.Ref.swap\\`$",
  hout "." under "--report --only conv-loop" × 0]
def main (args : List String) : IO Unit := do
  let r ← IO.mkRef (none : Option (Array UInt64))
  fill ((args.headD "10").toNat!) #[1, 2, 3] r
  IO.println ((← r.get).map (·.size))
