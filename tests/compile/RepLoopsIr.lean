import Leaner.Annot.Expect
import Hpl.Front.RepLoops

open Hpl

@[expect elab]
def named (n : Lean.Name) (body : Code) : Decl :=
  { name := n, formals := [{ x := 0, tl := .bool }], ret := .bool, body }

def callAt (x : Nat) (g : Lean.Name) (k : Code) : Code :=
  .let x .bool false (.call g [0]) k

def cycles : Program := { decls := [
  named `outer (.jp 1 [] {} (.let 1 .bool false (.pap `thunk "thunk" 1 []) <|
    .jp 2 [] {} (callAt 2 `dead (.jmp 2 [])) <|
    .cases 0 [(0, callAt 3 `bridge (.jmp 1 []))] (some (.ret 0))) (callAt 4 `setup (.jmp 1 []))),
  named `setup (.let 1 .bool false (.var 0) (.ret 1)),
  named `bridge (callAt 1 `leaf (.ret 1)),
  named `leaf (.let 1 .bool false (.var 0) (.ret 1)),
  named `thunk (.let 1 .bool false (.var 0) (.ret 1)),
  named `dead (.let 1 .bool false (.var 0) (.ret 1)),
  named `left (callAt 1 `right (.ret 1)),
  named `right (.jp 1 [] {} (callAt 1 `left (callAt 2 `bridge (.ret 2))) (.jmp 1 [])),
  named `self (callAt 1 `self (.ret 1)) ] }

def origins (f : Lean.Name) (x : Nat) := (Rep.loopReach cycles).getD (f, x) []

#guard origins `outer 1 == [(`outer, some 1)]
#guard origins `outer 2 == []
#guard origins `outer 3 == [(`outer, some 1)]
#guard origins `outer 4 == []
#guard origins `setup 1 == []
#guard origins `dead 1 == []
#guard origins `thunk 1 == []
#guard origins `self 1 == [(`self, none)]
#guard (origins `left 1).length == 3
#guard (origins `left 1).contains (`right, some 1)
#guard origins `right 2 == origins `left 1
#guard (origins `leaf 1).length == 4
#guard (origins `leaf 1).contains (`outer, some 1)
#guard origins `leaf 1 == origins `bridge 1
#guard origins `leaf 1 == (Rep.loopReach (cycles.withDecls cycles.decls.reverse)).getD (`leaf, 1) []

def sets := Rep.loopSets cycles

def viaSets (f : Lean.Name) (x : Nat) : List Rep.Block := ((sets.setOf[(f, x)]?).map sets.members).getD []

def lets : List (Lean.Name × Nat) :=
  [(`outer, 1), (`outer, 2), (`outer, 3), (`outer, 4), (`setup, 1), (`bridge, 1), (`leaf, 1), (`thunk, 1), (`dead, 1),
   (`left, 1), (`right, 1), (`right, 2), (`self, 1)]

#guard lets.all fun (f, x) => viaSets f x == origins f x
#guard sets.setOf[(`leaf, 1)]? == sets.setOf[(`bridge, 1)]?
