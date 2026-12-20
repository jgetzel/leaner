import Leaner.Annot.Expect
import Hpl.Pass.Trmc
import Hpl.Sem.Interp
open Hpl

@[expect elab]
def site (psz : Nat) (pfs : List (Slot × Operand)) (extra : Code → Code := id) : Code :=
  .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.call `f [3]) <|
    .cases 4 [(0, .let 5 (.internal) false (.proj (.obj 0) 4) <| .let 6 (.internal) false (.proj (.obj 1) 4) <| extra <|
      .let 7 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 2), (.obj 1, 6)]) <| .let 8 (.internal) false (.ctor 0 psz 0 0 pfs) (.ret 8))] none

def fn (bsz : Nat) (bfs : List (Slot × Operand)) (s : Code) : Decl :=
  { name := `f, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .cases 0 [(0, .let 10 (.internal) false (.ctor 5 1 0 0 [(.obj 0, 0)]) <| .let 1 (.internal) false (.ctor 0 bsz 0 0 bfs) (.ret 1)), (1, s)] none }

def taken (d : Decl) : Bool := (Trmc.program true { decls := [d], exts := [] }).2.contains "trmc\tf\tf._hpl_trmc\tsites=1\tpair"

def runF (d : Decl) (trmc : Bool) (arg : Interp.OV) : Option Interp.OV :=
  let p : Program := { decls := [d], exts := [] }
  let p := if trmc then (Trmc.program true p).1 else p
  match (Interp.run { decls := declMap p.decls, exts := extMap p.exts } `f [arg]).result with
  | .ok v => some v
  | .error _ => none

def nil : Interp.OV := .box 0
def cons (h : Nat) (t : Interp.OV) : Interp.OV := .ctor 1 [.box h, t] []
def l2 : Interp.OV := cons 7 (cons 9 nil)

def good := fn 2 [(.obj 0, 0), (.obj 1, 0)] (site 2 [(.obj 0, 5), (.obj 1, 7)])
#guard taken good
#guard runF good false l2 == some (.ctor 0 [nil, l2] [])
#guard runF good true l2 == some (.ctor 0 [nil, l2] [])

def uncovered := fn 3 [(.obj 0, 0), (.obj 1, 0), (.obj 2, 10)] (site 3 [(.obj 0, 5), (.obj 1, 7)])
#guard !taken uncovered
#guard runF uncovered false l2 == some (.ctor 0 [nil, l2, nil] [])
#guard runF uncovered true l2 == some (.ctor 0 [nil, l2, nil] [])

def otherSize := fn 3 [(.obj 0, 0), (.obj 1, 0)] (site 2 [(.obj 0, 5), (.obj 1, 7)])
#guard !taken otherSize
#guard runF otherSize false nil == some (.ctor 0 [nil, nil, nil] [])
#guard runF otherSize true nil == some (.ctor 0 [nil, nil, nil] [])

def twice := fn 2 [(.obj 0, 0), (.obj 1, 0)]
  (site 2 [(.obj 0, 5), (.obj 1, 7), (.obj 1, 9)] (.let 9 (.internal) false (.proj (.obj 1) 4)))
#guard !taken twice
#guard runF twice false l2 == some (.ctor 0 [nil, nil] [])
#guard runF twice true l2 == some (.ctor 0 [nil, nil] [])

def late := fn 2 [(.obj 0, 0), (.obj 1, 0)]
  (.let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.call `f [3]) <|
    .cases 4 [(0, .let 5 (.internal) false (.proj (.obj 0) 4) <| .let 6 (.internal) false (.proj (.obj 1) 4) <|
      .let 9 (.internal) false (.ctor 5 1 0 0 [(.obj 0, 2)]) <|
      .let 7 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 9), (.obj 1, 6)]) <| .let 8 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 5), (.obj 1, 7)]) (.ret 8))] none)
#guard taken late
#guard runF late true l2 == runF late false l2
#guard (runF late false l2).isSome
