import Leaner.Annot.Expect
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Unbox.Program
import Hpl.Pass.Closure

open Hpl

@[expect elab]
def callbackKey : Ty.Lean := .arrow (.app ``Array [] [.u8Ty]) .boolTy

private def callback := { Place.TL.stated callbackKey .obj with ty := .fn [.array .scalar] .scalar }
private def arrayOf (k : Ty.Lean) (t : Place.LTy) := { Place.TL.stated (.app ``Array [] [k]) .obj with ty := .array t }
private def callbacks := arrayOf callbackKey callback.ty
private def relay : Decl := { name := `relay, formals := [{ x := 0, tl := callbacks }], ret := callbacks, body := .ret 0 }

private def read (a : Operand) : Code :=
  .let 10 callback false (.prim `Array.getInternal [a, 1]) (.ret 10)

private def store (e : Expr) : Code := .let 8 callbacks false e (read 8)

private def branch (other : Operand) : Code :=
  .jp 11 [(9, callbacks)] {} (read 9) <|
  .cases 2 [(0, .jmp 11 [6])] (some (.jmp 11 [other]))

private def targets (k : Code) (input := callbacks) : Option (List (Lean.Name × Nat)) :=
  let d : Decl := {
    name := `select, formals := [{ x := 0, tl := input }, { x := 1, tl := .nat }, { x := 2, tl := .bool }, { x := 13, tl := callback }], ret := callback,
    body := .let 3 callback false (.pap `shallow "shallow" 2 [1]) <|
      .let 4 callback false (.lit (.static (.clo `packed "packed" 1 []))) <|
      .let 5 callbacks false (.prim `Array.mkEmpty [1]) <|
      .let 6 callbacks false (.prim `Array.push [5, 3]) <|
      .let 7 callbacks false (.prim `Array.push [5, 4]) k }
  Unbox.callbackTargets {(`relay, relay)} d 10

private def mixed (k : Code) : Bool :=
  (targets k).any fun xs => xs.length == 2 && xs.contains (`shallow, 1) && xs.contains (`packed, 0)

#guard targets (read 6) == some [(`shallow, 1)]
#guard targets (store (.prim `Array.push [0, 3])) == none
#guard targets (store (.prim `Array.append [0, 6])) == none
#guard targets (store (.prim `Array.append [6, 0])) == none
#guard targets (store (.prim `Array.push [0, 3])) (arrayOf .anyTy .leaf) == none
#guard targets (store (.prim `Array.push [0, 3])) (arrayOf .anyTy .leaf) == none
#guard targets (store (.prim `Array.push [0, 3])) (arrayOf (.const `MyOpaque) .any) == none
#guard mixed (store (.prim `Array.push [6, 4]))
#guard mixed (store (.prim `Array.append [6, 7]))
#guard mixed (branch 7)
#guard targets (branch 0) == none
#guard mixed (.let 11 callbacks false (.call `relay [6]) <|
  .let 12 callbacks false (.call `relay [7]) (store (.prim `Array.append [11, 12])))
#guard targets (.let 11 callbacks false (.call `relay [6]) <|
  .let 12 callbacks false (.call `relay [0]) (store (.prim `Array.append [11, 12]))) == none
#guard mixed (.let 10 callback false (.prim `Array.get!Internal [4, 6, 1]) (.ret 10))
#guard targets (.let 10 callback false (.prim `Array.get!Internal [13, 6, 1]) (.ret 10)) == none

private def writeTwice (second : Operand) : Code :=
  .let 11 callbacks false (.prim `Array.push [7, 4]) <|
  .let 12 .nat false (.lit (.nat 0)) <|
  .let 14 .nat false (.lit (.nat 1)) <|
  .let 15 callbacks false (.prim `Array.set [11, 12, 3]) <|
  store (.prim `Array.set [15, second, 4])

#guard targets (writeTwice 12) == some [(`packed, 0)]
#guard mixed (writeTwice 14)

private def alternatives (reuse := false) (mismatch := false) (unused := false) (castArg := false)
    (castResult := false) (castCall := false) (missing := false)
    (onlyTest := false) (onlyCall := false) (wrongKind := false) : List Nat × List Nat :=
  let pair := Ty.Lean.app ``Prod [] [.u8Ty, .u8Ty]
  let a := Ty.Lean.app ``Array [] [pair]
  let c := Place.TL.stated (.arrow a (.arrow a .natTy)) .obj
  let cell := Place.TL.stated a .obj
  let recTy := Layout.structRec 0 [(.scalar 0 0 .u8, .u8), (.scalar 0 1 .u8, .u8)]
  let arr (planar : Bool) := Ty.arr (.struct (.lean pair) (if planar then Layout.planar recTy else recTy))
  let packed := Place.TL.stated a (arr false)
  let ps := [.obj, arr false]
  let entry : Decl := {
    name := flatEntryName `consume 1, made := [(`consume, .flat 1)]
    formals := [{ x := 0, tl := c }, { x := 1, tl := cell }, { x := 2, tl := .stated a (arr mismatch) }]
    ret := .nat, body := .let 3 .nat false (.lit (.nat 1)) (.ret 3) }
  let call := Code.let 5 .nat castCall (.ap 0 [{ var := 1, cast := if castArg then some cell.ty else none }, 4])
    (.ret { var := 5, cast := if castResult then some Place.TL.nat.ty else none })
  let slow := Code.let 4 cell false (.box (arr false) 2) call
  let slow := if unused then Code.let 8 cell false (.box (arr false) 2) slow else slow
  let fast := Code.let 6 packed false (.unbox (arr false) 1) <|
    .let 7 .nat false (.op (.clo (.call ⟨4, [arr false, arr false], .obj⟩)) [0, 6, 2]) (.ret 7)
  let d : Decl := {
    name := `invoke, formals := [{ x := 0, tl := c }, { x := 1, tl := cell }, { x := 2, tl := packed }], ret := .nat
    body := .let 3 .bool false (.op (.clo (.test (.sig ⟨4, [arr false, arr false], .obj⟩) 0)) [0]) (.cases 3 [(0, slow), (1, fast)] none) }
  let more : List FlatSig := if reuse || onlyCall then [⟨9, ps, .obj⟩] else []
  let named := if onlyTest then [flatTestExt 9]
    else if wrongKind then [{ flatTestExt 9 with name := flatCallName 9 }]
    else []
  let q := Unbox.flatAlternatives {
    decls := if missing then [d] else [d, entry]
    exts := named, flats := ⟨4, [arr false, arr false], .obj⟩ :: more }
  let calls := q.decls.flatMap fun f => f.body.collect fun
    | .let _ _ _ (.op (.clo (.call s)) _) _ => [s.idx]
    | _ => []
  (calls, q.flats.map (·.idx))

#guard alternatives == ([5, 4], [5, 4])
#guard alternatives (reuse := true) == ([9, 4], [4, 9])
#guard alternatives (mismatch := true) == ([4], [4])
#guard alternatives (missing := true) == ([4], [4])
#guard alternatives (unused := true) == ([4], [4])
#guard alternatives (castArg := true) == ([4], [4])
#guard alternatives (castResult := true) == ([4], [4])
#guard alternatives (castCall := true) == ([4], [4])
#guard alternatives (onlyTest := true) == ([5, 4], [5, 4])
#guard alternatives (onlyCall := true) == ([9, 4], [4, 9])
#guard alternatives (wrongKind := true) == ([5, 4], [5, 4])
