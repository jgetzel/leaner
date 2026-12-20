import Leaner.Annot.Expect
import Hpl.Pass.RC
import Hpl.Pass.Wf

open Hpl Hpl.RC

@[expect elab]
def rcCtx : Ctx := { objs := {1, 2, 3}, unowned := {}, masks := {}, consts := {}, jpp := {1, 2} }

#guard uses { rcCtx with masks := ({} : Std.HashMap Lean.Name (List Bool)).insert `f [false, true, true] } (.call `f [.of 1, .of 2, .of 4, .of 3, .of 1]) == ([1, 3, 1], [2])
#guard uses { rcCtx with masks := ({} : Std.HashMap Lean.Name (List Bool)).insert `f [true, false, true, true] } (.prim `f [.of 1, .of 2, .of 1]) == ([2], [1, 1])
#guard uses rcCtx (.op (.arr .push .obj) [.of 1, .of 2, .of 3]) == ([1, 2], [])
#guard uses rcCtx (.op (.arr .get .obj) [.of 1, .of 2]) == ([], [1, 2])

private def decl (body : Code) : Decl := { name := `f, formals := [], ret := .nat, body }

#guard Id.run do
  let b := Code.jp 7 [(1, .nat)] {} (.ret (.of 1))
    (.jp 8 [(2, .nat), (3, .nat)] {}
      (.cases (.of 9) [(0, .jmp 8 [.of 3, .of 2])] (some (.jmp 7 [.of 2])))
      (.cases (.of 9) [(0, .jmp 7 [.of 4]), (1, .jmp 8 [.of 5, .of 6])] (some (.jmp 8 [.of 7, .of 8]))))
  let d := { (decl b) with formals := [4, 5, 6, 7, 8, 9].map fun x => { x, tl := .nat } }
  let params := jpParams d
  return (Wf.declWhy {} false d).isNone &&
    jumpPairs {} b == [(2, 3), (3, 2), (1, 2), (1, 4), (2, 5), (3, 6), (2, 7), (3, 8)] &&
    params.size == 3 && [1, 2, 3].all params.contains

#guard Id.run do
  let inner := Code.jp 7 [(2, .nat), (3, .nat)] {} (.jmp 7 [.of 4]) (.jmp 7 [.of 6, .of 7, .of 8])
  let b := Code.cases (.of 9) [(0, inner)] (some (.jmp 7 [.of 1]))
  return !Wf.jd [7] b && jumpPairs {(7, [10])} b == [(2, 4), (2, 6), (3, 7), (10, 1)]

private def jump (xs : List Operand) : Code :=
  .jp 7 [(1, .nat), (2, .nat)] {} (.ret (.of 1)) (.jmp 7 xs)

#guard Id.run do
  let b := jump [.of 2, .of 3]
  let (o, ob) := ownedSweep rcCtx (decl b) ({1}, {1}) b
  return o.toList == (insertAll {} [1, 2]).toList && ob.toList == o.toList

#guard Id.run do
  let b := jump [.of 2, .of 3, .of 4]
  let (o, ob) := ownedSweep rcCtx (decl b) ({}, {}) b
  return o.toList == (insertAll {} [2, 3]).toList && ob.isEmpty

#guard Id.run do
  let b := Code.cases (.of 9) [(0, jump [.of 2, .of 3])] (some (.jmp 8 [.of 5]))
  let c := { rcCtx with objs := rcCtx.objs.insert 5 }
  let (o, jb) := jpBorrow c (decl b) fun _ _ => {2}
  return jb == [1] && o.toList == (insertAll {} [5, 2, 3]).toList

private def projectionChain (n : Nat) : VarSet × List Var :=
  let b := (List.range n).foldr (fun i k => Code.let (i+1) .nat false (.proj (.obj 0) (.of (i+2))) k)
    (.let 1000 .nat false (.var (.of 1)) (.ret (.of 1000)))
  let c := { rcCtx with objs := insertAll {} (List.range 70), jpp := {}, projOwn := true }
  jpBorrow c (decl b) fun _ _ => {}

#guard Id.run do
  let (o, jb) := projectionChain 63
  return jb.isEmpty && o.size == 64 && o.contains 64 && !o.contains 65

#guard Id.run do
  let (o, jb) := projectionChain 64
  return jb.isEmpty && o.size == 65 && o.contains 65 && !o.contains 66
