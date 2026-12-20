import Leaner.Annot.Expect

@[expect run, flags "--runtime" "hpl" "-Z" "allow-rt" "-T" "certify", variant "--allocator" "mimalloc", exec args "3"]
def main (args : List String) : IO Unit := do
  let a := #[1, 2, args.length]
  IO.println (a[args.length + 5]!)
  IO.println ((a.set! (args.length + 7) 9).size)
  IO.println (a.foldl (· + ·) 0)
