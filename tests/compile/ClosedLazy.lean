import Leaner.Annot.Expect

@[noinline] partial def spin (x : UInt64) : UInt64 := spin (x * 3 + 1)

@[noinline] def bad (k : UInt64) : UInt64 := (#[(3 : UInt64), 7])[(k % 8).toNat]! + 1

@[noinline] def badB (k : UInt8) : Bool := (#[] : Array Bool)[(k % 8).toNat]!

@[noinline] def never (n : Nat) (r : IO.Ref UInt64) : IO Unit := do
  for j in [0:n] do
    if j == n + 5 then r.modify (· + bad 6)
    if j == n + 7 then r.modify (· + spin 9)
    r.modify (· + j.toUInt64)

@[noinline] def taken (n : Nat) (r : IO.Ref UInt64) : IO Unit := do
  for j in [0:n] do
    if badB 22 && j % 5 == 5 then r.set 1
    r.modify (· + bad 6 + j.toUInt64)

@[noinline] def later (n : Nat) (r : IO.Ref UInt64) : IO Unit := do
  for j in [0:n] do
    if j % 4 == 3 then r.modify (· + bad 5)
    r.modify (· + j.toUInt64)

@[expect run, flags "--runtime" "lean",
  variant "-Z" "disable=consteval",
  variant "--runtime" "hpl",
  err "index out of bounds" × 3,
  c "hpl__closed" in "taken",
  c "hpl__closed" in "later",
  herr "consteval .*taken.*_hpl_closed_[0-9a-f]+ kept .*why=panics" under "--explain"]
def main (args : List String) : IO Unit := do
  let r ← IO.mkRef (0 : UInt64)
  never (args.length + 10) r
  IO.println s!"never {← r.get}"
  taken (args.length + 10) r
  IO.println s!"taken {← r.get}"
  later (args.length + 10) r
  IO.println s!"later {← r.get}"
