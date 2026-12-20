import Leaner.Annot.Expect
structure Box where
  xs : List UInt64

@[noinline] def halves (b : Box) (k : Nat) : List UInt64 × List UInt64 := b.xs.splitAt k
@[noinline] def build (n : Nat) : Box := { xs := (List.range n).map (·.toUInt64 * 3) }
@[noinline] def sumL (xs : List UInt64) : UInt64 := xs.foldl (· + ·) 0
@[noinline] def scale (b : Box) (c : UInt64) : List UInt64 := b.xs.map (· * c + 1)
@[noinline] def mulB (b d : Box) : List UInt64 := List.zipWith (· * ·) b.xs d.xs

@[expect run,
  record "clone" "halves" "List.splitAt._redArg" "cloned" "calls List.splitAt._redArg._hpl_lib" × 1,
  record "clone" "List.splitAt._redArg._hpl_lib" "List.splitAt.go._redArg" "cloned" "calls List.splitAt.go._redArg._hpl_lib" × 1,
  record "clone" "List.splitAt.go._redArg._hpl_lib" "List.splitAt.go._redArg" "cloned" "calls List.splitAt.go._redArg._hpl_lib" × 1,
  record "clone" "mulB" "_private.Init.Data.List.Impl.0.List.zipWithTR.go._redArg" "cloned" "*",
  record "clone" "_private.Init.Data.List.Impl.0.List.zipWithTR.go._redArg._hpl_lib.k*" "_private.Init.Data.List.Impl.0.List.zipWithTR.go._redArg" "cloned" "*"]
def main (args : List String) : IO UInt32 := do
  let b := build (20 + args.length)
  for k in [0, 1, 7, 19, 20, 21, 40] do
    let (l, r) := halves b k
    IO.println s!"{k}: {sumL l} {sumL r} {l.length} {r.length} {l.head?} {r.head?} {l.getLast?}"
  let (l, r) := halves (build 0) 3
  IO.println s!"empty: {l.length} {r.length}"
  let m := scale b 5
  let z := mulB b (build 7)
  IO.println s!"map: {sumL m} {m.length} {m.head?} zipWith: {sumL z} {z.length} {z.getLast?}"
  return 0
