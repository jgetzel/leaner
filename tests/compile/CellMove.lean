import Leaner.Annot.Expect
inductive Allow where
  | yes (fits : Bool)
  | no

structure Group where
  flat : Bool
  allow : Allow
  items : List Nat

@[noinline, expect decl,
  noc "hpl_[sv][0-9]*_(box|unbox)" in "^step($|\\.)"]
def step : Nat → List Group → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | n+1, g :: gs, acc =>
    match g.items with
    | [] => step n gs (acc + 1)
    | i :: is =>
      let acc := match g.allow with
        | .yes true => acc + i * 2
        | .yes false => acc + i
        | .no => if g.flat then acc + 3 else acc + 5
      if i % 7 == 0 then step n ({ g with items := is, allow := .no } :: gs) acc
      else step n ({ g with items := is } :: { g with items := [i / 2] } :: gs) acc

@[expect run]
def main (args : List String) : IO Unit := do
  let k := args.length
  let gs := (List.range 50).map fun j => { flat := j % 2 == 0, allow := if j % 3 == 0 then .no else .yes (j % 5 == 0), items := List.range (j + k) : Group }
  IO.println s!"{step 100000 gs 0}"
