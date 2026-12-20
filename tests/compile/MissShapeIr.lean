import Leaner.Annot.Expect
import Hpl.Driver.MissShape

open Hpl

@[expect elab]
def obj : Place.TL := .internal

def reader (name : Lean.Name) (borrowed : List Var := [0,1]) : Decl :=
  let formals : List Decl.Param := [0,1].map fun x => { x, tl := obj, borrowed := borrowed.contains x }
  { name, formals, ret := obj, body := .ret 0 }

def subjects (body : Code) : Array String :=
  let d : Decl := { reader `caller with body }
  let p : Program := {
    decls := [d, reader `older, reader `newer, reader `first [1], reader `second [0]],
    exts := [{
      name := `consume, kind := .standard "consume", ret := .obj,
      params := [{ty := .obj, borrow := false, erased := false}] }] }
  (MissShape.program p).map (·.subject)

def readBoth (k : Code) : Code :=
  .let 2 obj false (.call `older [0,1]) <| .let 3 obj false (.call `newer [0,1]) k

def store (f : Lean.Name) (ys : List Operand) (k : Code := .ret 6) : Code :=
  .let 6 obj false (.prim f ys) k

def repeated (f : Lean.Name) (ys : List Operand := [0,1,4]) (k : Code := .ret 6) : Array String :=
  subjects <| readBoth <| .let 4 obj false (.call f [2,2]) (store `put ys k)

#guard repeated `first == #["older,put"]
#guard repeated `second == #[]
#guard repeated `first [0,0,4] == #["older,put"]
#guard repeated `first [0,1,4] (.jp 1 [] {} (.ret 0) (.jmp 1 [1])) == #[]
#guard repeated `first [0,1,4] (.cases 0 [(0, .dec 1 (.ret 6))] none) == #[]
#guard repeated `first [0,1,4] (.inc 0 1 (.ret 6)) == #["older,put"]

def pair (k : Code) : Code :=
  .let 4 obj false (.prim `consume [2]) <| .let 5 obj false (.prim `consume [3]) k

def both (name : Lean.Name) := store name [0,1,4,5]

def aliases : Code :=
  .let 4 obj false (.var 2) <| .let 5 obj false (.var 3) (both `outside)

#guard subjects (readBoth (pair (.jp 1 [] {} (both `body)
  (.cases 0 [(0, both `left), (1, both `body)] (some (both `other)))))) ==
  #["newer,body","older,body","newer,other","older,other","newer,left","older,left"]

#guard subjects (readBoth (.jp 1 [] {} (pair (both `body)) aliases)) ==
  #["newer,body","older,body"]

#guard subjects (readBoth (.cases 0 [(0, aliases)] (some (pair (both `inside))))) ==
  #["newer,inside","older,inside"]

#guard subjects (readBoth (.let 4 obj false (.mk [2,3,2]) <|
  .let 5 obj false (.var 4) (.let 6 obj false (.call `put [0,1,5]) (.ret 6)))) == #["newer,put"]

#guard subjects (readBoth (.jp 1 [] {} aliases (pair (both `inside)))) ==
  #["newer,inside","older,inside"]

#guard subjects (readBoth (.cases 0 [(0, pair (both `inside))] (some aliases))) ==
  #["newer,inside","older,inside"]

def opSubjects (o : HplOp) (xs : List Operand) : Array String :=
  subjects <| readBoth <| .let 4 obj false (.op o xs) (store `put [0,1,4])

#guard opSubjects (.cat ⟨true, [.elem 1], none⟩) [2,3] == #["older,put"]
#guard opSubjects (.cat ⟨false, [.elem 0, .elem 1], none⟩) [2,3] == #[]
#guard opSubjects (.drop .get) [2,0] == #[]
#guard opSubjects (.excl (.write (.arr .arr .set))) [0,2,0,3,0] == #["newer,put", "older,put"]
#guard opSubjects (.excl (.write (.arr .arr .set))) [2,0,3,0,0] == #[]
