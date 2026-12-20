import Leaner.Annot.Expect
import Hpl.Pass.Kjp
import Hpl.Front.IRUtil

open Hpl

namespace FieldIndexIr

@[expect elab]
def body : Code :=
  .let 1 .nat false (.proj (.obj 2) 0) <|
  .jp 1 [(3, .nat), (4, .nat)] {} (.let 5 .nat false (.field 0 0) <| .ret 5) <|
  .cases 0 [(1, .let 6 .nat false (.vfield 2 1 0) <| .jmp 1 [6, 6])] none

#guard
  let ix := Fields.Index.of body
  let proj := Fields.Index.of body .zero true
  !ix.cased.contains 0 && proj.cased.contains 0 &&
    (ix.reads 0).map (·.2.1) == [1, 5, 6] && (proj.reads 0).map (·.2.1) == [1] &&
    ix.jps.toList.map (·.2.2.1) == [3, 4] &&
    (ix.uses[6]? matches some [Fields.Use.jmp 1 1, Fields.Use.jmp 1 0]) &&
    (ix.uses[0]? matches some [Fields.Use.proj (.obj 1), Fields.Use.cased, Fields.Use.proj (.obj 0), Fields.Use.proj (.obj 2)])

def build (k : Code) : Code :=
  .let 1 (.stated .usizeTy .obj) false (.ctor 0 1 0 0 [(.obj 0, 0)]) <|
  .let 2 (.stated .usizeTy .obj) false (.box .usize 1) <|
  .let 3 .nat false (.ctor 1 1 0 0 [(.obj 0, 2)]) k

#guard
  let c := Code.cases 4 [(0, build (.ret 3))] (some (build (.let 5 .nat false (.call `g [3, 3]) (.ret 5))))
  let ix := Fields.Index.of c .zero
  !ix.cased.contains 4 && (Fields.Index.of c).cased.contains 4 &&
    (ix.uses[0]? matches some [Fields.Use.ctor false, Fields.Use.ctor true]) &&
    (ix.uses[2]? matches some [Fields.Use.ctor false, Fields.Use.ctor true]) &&
    (ix.uses[3]? matches some [Fields.Use.call `g 1, Fields.Use.call `g 0, Fields.Use.ret])

def jump (x tag : Nat) : Code :=
  .let x .nat false (.ctor tag 0 0 0 []) (.jmp 1 [.of x])

def join (k : Code) : Code := .jp 1 [(6, .nat)] {} (.jmp 1 [0]) k

def incoming (c k : Code) (i : Nat) : Option (List Nat) :=
  let counts := Fuse.countUses {} c
  let ix := Kjp.Jumps.of counts c
  (Kjp.jumped (ix.incoming 1 counts {} k) i).map (·.map Prod.fst)

def k : Code := .cases 0 [(0, jump 1 7), (1, jump 2 8)] (some (jump 3 9))

#guard incoming (join k) k 0 == some [7, 8, 9]
#guard incoming (join k) k 1 == none
#guard incoming (.cases 0 [(0, join k)] (some (join (jump 4 2)))) k 0 == some [7, 8, 9]

#guard
  let unknown := Code.cases 0 [(0, jump 1 7)] (some (.jmp 1 [1]))
  incoming (join unknown) unknown 0 == none

end FieldIndexIr
