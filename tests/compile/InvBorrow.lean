import Leaner.Annot.Expect
@[expect decl] def scan (xs : Array Nat) (w lim stop : Nat) : Int × Nat := Id.run do
  let mut acc : Int := 2 ^ 64
  let mut best := 0
  let mut i := 0
  while i < xs.size do
    let mut j := i
    let mut ok := true
    while ok && j < xs.size && j < i + w do
      if xs[j]! >= stop then return (acc, best)
      if xs[j]! >= lim then ok := false
      j := j + 1
    if ok then
      acc := if i % 2 == 0 then acc + xs[i]! else acc - xs[i]!
      if xs[i]! > best then best := xs[i]!
    i := i + 1
  return (acc, best)

@[expect run,
  prof sum "\"event\":\"inc\".*\"fn\":\"[^\"]*scan\\." under "--decl scan" ≤ 6,
  prof sum "\"event\":\"inc\".*\"fn\":\"[^\"]*scan\\." under "--decl scan" ≥ 1,
  oracle "^oracle\\tsummary" under "!"]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 20000
  let xs := (Array.range n).map fun i => (i * 7919 + 13) % 1000
  IO.println s!"{scan xs 4 990 1000}"
  IO.println s!"{scan xs 3 900 999}"
  IO.println s!"{scan (xs.push 5000) 2 2000 3000}"
