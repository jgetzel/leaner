import Leaner.Annot.Expect
@[inline] def keyword (kw : String) (s : List Char) : Option (List Char) := Id.run do
  let mut s := s
  for c in kw.toList do
    match s with
    | x :: r => if x == c then s := r else return none
    | [] => return none
  return some s

@[noinline, expect decl, noc "lean_string_data" in "^count$"] def count (xs : List (List Char)) : Nat := Id.run do
  let mut n := 0
  for x in xs do
    if (keyword "true" x).isSome || (keyword "null" x).isSome then n := n + 1
  return n

@[expect run] def main (args : List String) : IO Unit := do
  let ws := ["true", "null", "nope", "tru", "nullx", ""].map (·.toList)
  let xs := (List.range (100 + args.length)).map fun i => ws[i % ws.length]!
  IO.println s!"{count xs}"
