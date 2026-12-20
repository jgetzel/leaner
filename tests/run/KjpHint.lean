import Leaner.Annot.Expect
structure St where
  cs : Array Char
  i : Nat
abbrev P := StateT St (Except String)
def peek : P (Option Char) := do
  let s ← get
  return s.cs[s.i]?
def bump : P Unit := modify fun s => { s with i := s.i + 1 }
def fail {α} (m : String) : P α := do throw s!"regex: {m} at {(← get).i}"
@[expect decl] def parseClass : P (Bool × List (Char × Char)) := do
  let neg ← do
    if (← peek) == some '^' then bump; pure true else pure false
  let rec loop (acc : List (Char × Char)) (fuel : Nat) : P (List (Char × Char)) := do
    match fuel with
    | 0 => fail "class too long"
    | fuel + 1 =>
    match ← peek with
    | none => fail "unterminated class"
    | some ']' => bump; return acc.reverse
    | some lo =>
      bump
      let s ← get
      if s.cs[s.i]? == some '-' && s.cs[s.i + 1]? != some ']' && s.cs[s.i + 1]?.isSome then
        let hi := s.cs[s.i + 1]!
        modify fun s => { s with i := s.i + 2 }
        loop ((lo, hi) :: acc) fuel
      else loop ((lo, lo) :: acc) fuel
  let rs ← loop [] 256
  return (neg, rs)
@[expect run] def main : IO Unit := do
  match (parseClass.run ⟨"^a-c]".toList.toArray, 0⟩) with
  | .ok (r, _) => IO.println (repr r)
  | .error e => IO.println e
