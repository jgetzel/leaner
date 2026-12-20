import Leaner.Annot.Expect
import Hpl.Pass.Narrow

open Hpl Hpl.Narrow

@[expect elab]
def literal (n : Nat) : Decl :=
  { name := `same, formals := [{ x := 0, tl := .nat }], ret := .nat,
    body := .let 1 .nat false (.lit (.nat n)) (.ret 1) }

#guard Id.run do
  let d := literal 1
  let e := literal 2
  let f := { d with formals := d.formals.map ({ · with borrowed := true }) }
  let (x, s) := (solve d [] [] []).run (Memo.new { bits := 64 })
  let (y, s) := (solve e [] [] []).run s
  let (z, s) := (solve f [] [] []).run s
  let (x', s) := (solve d [] [] []).run s
  return s.runs.size == 3 && x.decl == d && y.decl == e && z.decl == f && x'.decl == x.decl

#guard Id.run do
  let d := literal 1
  let (_, s) := (solve d [] [] []).run (Memo.new { bits := 64 })
  let (_, s) := (solve d [(0, 5)] [] []).run s
  let (_, s) := (solve d [(0, 5)] [(0, 2)] []).run s
  let (_, s) := (solve d [(0, 5)] [(0, 2)] [.lower 0 1]).run s
  let (_, s) := (solve d [(0, 5)] [] []).run s
  return s.runs.size == 4
