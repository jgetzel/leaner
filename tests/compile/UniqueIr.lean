import Leaner.Annot.Expect
import Hpl.Back.EmitC.Program
import Hpl.Front.DeclEq
import Hpl.Pass.DeclFacts
import Hpl.Pass.Unique
import Hpl.Pass.Unique.Facts
import Hpl.Sem.Interp
import Hpl.Pass.RcCheck
open Hpl

def listData : Place.LData := { name := "List", params := [0], ctors := [[], [{ ty := .var 0 [], lean := .obj 0 }, { ty := .data "List" [.var 0 []], lean := .obj 1 }]] }
def pairData : Place.LData := { name := "P", ctors := [[{ ty := .leaf, lean := .obj 0 }, { ty := .leaf, lean := .obj 1 }]] }
def objL : Place.TL := { key := .listOf .natTy, ty := .data "List" [.leaf], lay := .obj }

@[expect elab] def arr : Ty := .arr .u64
def prog (k : Code) : Program := { ldata := [listData, pairData], decls := [{ name := `f, formals := [{ x := 0, tl := .usize }], ret := .internal, body := k }] }
def uniqOf (k : Code) : List Var := ((Unique.facts (prog k)).prog.decls.head?.map (·.uniq)).getD []
def freesOf (k : Code) : List Var := ((Unique.facts (prog k)).prog.decls.head?.map (·.frees)).getD []

def incSibling : Code :=
  .let 1 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .mkEmpty .u64) [0]) <| .let 2 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 1)]) <|
  .let 3 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.proj (.obj 0) 2) <| .inc 3 1 <|
  .let 4 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.proj (.obj 0) 2) <| .let 5 (.internal) false (.reset 1 2 [(0, 4)]) <|
  .let 6 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .push .u64) [4, 0]) <|
  .let 7 (.internal) false (.reuse 5 0 2 0 0 false [(.obj 0, 6), (.obj 1, 3)]) <| .ret 7

def storedSibling : Code :=
  .let 1 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .mkEmpty .u64) [0]) <| .let 2 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 1)]) <|
  .let 3 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.proj (.obj 0) 2) <| .let 4 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.proj (.obj 0) 2) <|
  .let 5 (.internal) false (.reset 1 2 [(0, 4)]) <| .let 8 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 3)]) <|
  .let 6 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .push .u64) [4, 0]) <| .let 9 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .push .u64) [3, 0]) <|
  .let 7 (.internal) false (.reuse 5 0 2 0 0 false [(.obj 0, 6), (.obj 1, 8)]) <| .ret 7

def movedOut : Code :=
  .let 1 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .mkEmpty .u64) [0]) <| .let 2 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 1)]) <|
  .let 4 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.proj (.obj 0) 2) <| .let 5 (.internal) false (.reset 1 2 [(0, 4)]) <|
  .let 6 ((.stated (.app ``Array [] [.u64Ty]) arr)) false (.op (.arr .push .u64) [4, 0]) <| .let 7 (.internal) false (.reuse 5 0 1 0 0 false [(.obj 0, 6)]) <| .ret 7

def strLit : Code := .let 1 Place.TL.string false (.lit (.str "ab")) <| .let 2 Place.TL.nat false (.lit (.nat 0)) <| .dec 1 <| .ret 2

#guard uniqOf incSibling == []
#guard uniqOf storedSibling == []
#guard uniqOf movedOut == [4]
#guard freesOf strLit == []

def factsRunP (ds : List Decl) (args : List Interp.OV) (entry : Lean.Name := `f) : String :=
  let pf := (Unique.facts { ldata := [listData, pairData], decls := ds }).prog
  let cx : Interp.Ctx := { decls := declMap pf.decls, exts := extMap pf.exts, counted := true, facts := true }
  match (Interp.run cx entry args).result with
  | .ok _ => "ok"
  | .error (.bug s) => s
  | .error _ => "error"

def factsRun (f : Decl) (args : List Interp.OV) : String := factsRunP [f] args f.name

def spineJoin : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some { unique := true, spine := [[(1, [1])]] } }, { x := 1, tl := .u8 }], ret := .internal
    body := .jp 10 [(30, .internal), (31, .internal)] {}
      (.let 32 (.internal) false (.proj (.obj 1) 30) <| .inc 32 1 <| .dec 30 <| .let 33 (.internal) false (.var 32) <| .dec 33 <| .dec 31 <|
        .let 34 Place.TL.nat false (.lit (.nat 0)) <| .ret 34)
      (.cases 1 [(0, .let 20 Place.TL.nat false (.lit (.nat 0)) <| .jmp 10 [0, 20]),
                 (1, .let 21 (.internal) false (.proj (.obj 1) 0) <| .inc 21 1 <| .jmp 10 [0, 21])] none) }

def pendJoin : Decl :=
  { name := `f, formals := [{ x := 1, tl := .u8 }], ret := .internal
    body :=
      .let 3 Place.TL.nat false (.lit (.nat 7)) <| .let 4 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 3)]) <| .let 5 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 4)]) <|
      .let 6 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 5)]) <| .let 7 (.internal) false (.proj (.obj 0) 6) <| .inc 7 1 <| .dec 6 <|
      .jp 10 [(30, .internal)] {}
        (.let 40 (.internal) false (.var 7) <| .let 41 (.internal) false (.proj (.obj 0) 40) <| .inc 41 1 <| .dec 40 <| .let 42 (.internal) false (.var 41) <|
          .dec 42 <| .dec 30 <| .let 43 Place.TL.nat false (.lit (.nat 0)) <| .ret 43)
        (.cases 1 [(0, .let 20 Place.TL.nat false (.lit (.nat 0)) <| .jmp 10 [20]),
                   (1, .let 21 (.internal) false (.proj (.obj 0) 7) <| .inc 21 1 <| .jmp 10 [21])] none) }

def list2 : Interp.OV := .ctor 1 [.box 1, .ctor 1 [.box 2, .box 0] []] []
#guard !((Unique.facts { ldata := [listData, pairData], decls := [spineJoin] }).prog.decls.head?.any (·.frees.contains 33))
#guard !((Unique.facts { ldata := [listData, pairData], decls := [pendJoin] }).prog.decls.head?.any (·.frees.contains 42))
#guard factsRun spineJoin [list2, .int 1] == "ok" && factsRun spineJoin [list2, .int 0] == "ok"
#guard factsRun pendJoin [.int 1] == "ok" && factsRun pendJoin [.int 0] == "ok"

def passesEnsured (d : Decl) : Bool := d.body.any fun
  | .let y _ _ (.op (.excl (.ensure false)) [_]) (.let _ _ _ (.call `g [a]) _) => a.var == y
  | _ => false

def listSp : Mode := { unique := true, spine := [[(1, [1])]] }
def gFree : Decl := { name := `g, formals := [{ x := 0, tl := objL, mode := some { unique := true } }], ret := .internal
                      body := .dec 0 <| .let 1 Place.TL.nat false (.lit (.nat 0)) <| .ret 1 }

def reachableModes : Bool :=
  let used := { gFree with name := `used, formals := [{ x := 0, tl := objL }] }
  let spare := { used with name := `spare }
  let p : Program := { ldata := [listData], decls := [spare, used, gFree] }
  let result := (Unique.factsMemo {} p (fun _ => true) (fun _ => false) (fun _ => false) (· == `used)).run' none
  match result.prog.decls with
  | [a, b, c] => a == spare && b.assumed == [0] && b.frees == [0] && c == gFree
  | _ => false

#guard reachableModes

def kTail : Decl := { name := `k, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
                      body := .let 1 (.internal) false (.proj (.obj 1) 0) <| .inc 1 1 <| .dec 0 <| .let 2 (.internal) false (.call `g [1]) <| .ret 2 }
def kTail2 : Decl := { kTail with name := `k2, body := .let 1 (.internal) false (.proj (.obj 1) 0) <| .inc 1 1 <| .dec 0 <| .let 2 (.internal) false (.call `k [1]) <| .ret 2 }

def deepInc : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .inc 4 1 <|
      .let 6 (.internal) false (.call `k2 [0]) <| .dec 6 <| .ret 4 }

def keep : Decl := { name := `keep, formals := [{ x := 0, tl := .internal, borrowed := true }], ret := .internal, body := .inc 0 1 <| .ret 0 }
def keptField : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.call `keep [2]) <| .let 6 (.internal) false (.call `k [0]) <| .dec 6 <| .ret 4 }

def gBor : Decl := { name := `g, formals := [{ x := 0, tl := objL, mode := some { unique := true }, borrowed := true }], ret := .internal
                     body := .let 1 Place.TL.nat false (.lit (.nat 0)) <| .ret 1 }
def siblingInc : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp, borrowed := true }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .inc 4 1 <|
      .let 5 (.internal) false (.proj (.obj 1) 3) <| .let 6 (.internal) false (.call `g [5]) <| .dec 6 <| .ret 4 }

def jpBorrowed : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp, borrowed := true }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <|
      .jp 10 [(30, .internal)] {}
        (.let 5 (.internal) false (.proj (.obj 1) 3) <| .inc 5 1 <| .let 6 (.internal) false (.call `g [30]) <| .dec 6 <| .ret 5)
        (.jmp 10 [4]) }

def pairT : Ty := .struct (.lean (.app `P [] [])) (Layout.structRec 0 [(.obj 0, .obj), (.obj 1, .obj)])
def pairL : Place.TL := { key := .app `P [] [], ty := .data "P" [], lay := pairT }
def fstU : Mode := { comps := [true, false] }
def hFst : Decl := { name := `h, formals := [{ x := 0, tl := pairL, mode := some fstU }], ret := .internal
                     body := .let 1 (.internal) false (.field 0 0) <| .let 3 (.internal) false (.field 1 0) <| .dec 3 <| .let 2 (.internal) false (.call `g [1]) <| .ret 2 }
def keepF : Decl := { name := `keepF, formals := [{ x := 0, tl := (.stated (.app `P [] []) pairT), borrowed := true }], ret := .internal
                      body := .let 1 (.internal) false (.field 0 0) <| .inc 1 1 <| .ret 1 }
def keptStructField : Decl :=
  { name := `f, formals := [{ x := 0, tl := pairL, mode := some fstU }], ret := .internal
    body := .let 4 (.internal) false (.call `keepF [0]) <| .let 6 (.internal) false (.call `h [0]) <| .dec 6 <| .ret 4 }

def list3 : Interp.OV := .ctor 1 [.box 1, .ctor 1 [.box 2, .ctor 1 [.box 3, .box 0] []] []] []
#guard factsRunP [gFree, kTail, kTail2, deepInc] [list3] == "ok"
#guard factsRunP [gFree, kTail, keep, keptField] [list3] == "ok"
#guard factsRunP [gBor, siblingInc] [list3] == "ok"
#guard factsRunP [gBor, jpBorrowed] [list3] == "ok"
#guard factsRunP [gFree, hFst, keepF, keptStructField] [.struct [.ctor 1 [.box 1, .box 0] [], .ctor 1 [.box 2, .box 0] []]] == "ok"
#guard (Unique.retains { ldata := [listData, pairData], decls := [keepF] }).getD `keepF [] == [true]

def keepStep (n : Nat) : Code := .let 5 (.u8) false (.lit (.int .u8 n)) <| .let 6 (.internal) false (.call `keep4 [0, 0, 1, 2, 5]) <| .ret 6
def keep4 : Decl :=
  { name := `keep4, formals := [{ x := 0, tl := .internal, borrowed := true }, { x := 1, tl := .internal, borrowed := true }, { x := 2, tl := .internal, borrowed := true }, { x := 3, tl := .internal, borrowed := true }, { x := 4, tl := .u8 }], ret := .internal
    body := .cases 4 [(0, .inc 3 1 <| .ret 3), (1, keepStep 0), (2, keepStep 1), (3, keepStep 2)] none }
def longKeep : Decl :=
  { name := `f, formals := [{ x := 4, tl := .u8 }], ret := .internal
    body := .let 1 Place.TL.nat false (.lit (.nat 7)) <| .let 2 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 1)]) <|
      .let 3 (.internal) false (.call `keep4 [2, 1, 1, 1, 4]) <| .dec 2 <| .ret 3 }
#guard (Unique.retains { ldata := [listData, pairData], decls := [keep4, longKeep] }).getD `keep4 [] == [true, true, true, true, false]
#guard ((Unique.facts { ldata := [listData, pairData], decls := [keep4, longKeep] }).prog.decls.map fun d => (d.name, d.frees)) == [(`keep4, []), (`f, [])]
#guard factsRunP [keep4, longKeep] [.int 3] == "ok" && factsRunP [keep4, longKeep] [.int 0] == "ok"
def lenB : Decl := { name := `len, formals := [{ x := 0, tl := .internal, borrowed := true }], ret := .internal, body := .let 1 Place.TL.nat false (.lit (.nat 0)) <| .ret 1 }
def deepRead : Decl :=
  { deepInc with
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .let 5 (.internal) false (.call `len [4]) <| .dec 5 <|
      .let 6 (.internal) false (.call `k2 [0]) <| .ret 6 }
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, kTail, kTail2, lenB, deepRead] }).prog.decls.map fun d => (d.name, d.assumed, d.frees)) ==
  [(`g, [0], [0]), (`k, [0], [0]), (`k2, [0], [0]), (`len, [], []), (`f, [0], [])]
#guard factsRunP [gFree, kTail, kTail2, lenB, deepRead] [list3] == "ok"

def treeSp : Mode := { unique := true, spine := [[(1, [0, 1]), (2, [0])]] }
def kTree : Decl := { name := `k, formals := [{ x := 0, tl := objL, mode := some treeSp }], ret := .internal
                      body := .cases 0 [(1, .let 1 (.internal) false (.proj (.obj 1) 0) <| .inc 1 1 <| .dec 0 <| .let 2 (.internal) false (.call `g [1]) <| .ret 2)]
                        (some (.dec 0 <| .let 3 Place.TL.nat false (.lit (.nat 0)) <| .ret 3)) }
def unknownCtor : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some treeSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .inc 2 1 <| .let 6 (.internal) false (.call `k [0]) <| .dec 6 <| .ret 2 }
#guard factsRunP [gFree, kTree, unknownCtor] [.ctor 1 [.box 0, .ctor 2 [.box 0] []] []] == "ok"
def knownCtor : Decl :=
  { unknownCtor with
    body := .cases 0 [(1, .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 5 (.internal) false (.call `len [2]) <| .dec 5 <| .let 6 (.internal) false (.call `k [0]) <| .ret 6)]
      (some (.let 6 (.internal) false (.call `k [0]) <| .ret 6)) }
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, kTree, lenB, knownCtor] }).prog.decls.map fun d => (d.name, d.assumed, d.frees)) ==
  [(`g, [0], [0]), (`k, [0], [0]), (`len, [], []), (`f, [0], [])]
#guard factsRunP [gFree, kTree, lenB, knownCtor] [.ctor 1 [.box 0, .ctor 2 [.box 0] []] []] == "ok"

def aliasInc : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .inc 4 1 <|
      .inc 3 1 <| .inc 2 1 <| .dec 0 <| .let 6 (.internal) false (.call `g [2]) <| .dec 6 <| .dec 3 <| .ret 4 }
#guard factsRunP [gFree, aliasInc] [list3] == "ok"
def cousinInc : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some { unique := true } }, { x := 1, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 1)]) <| .let 3 (.internal) false (.ctor 1 1 0 0 [(.obj 0, 2)]) <|
      .let 12 (.internal) false (.proj (.obj 0) 3) <| .let 13 (.internal) false (.proj (.obj 0) 3) <|
      .let 14 (.internal) false (.proj (.obj 0) 12) <| .let 15 (.internal) false (.proj (.obj 1) 13) <| .inc 14 1 <| .inc 15 1 <|
      .let 16 (.internal) false (.proj (.obj 0) 3) <| .inc 16 1 <| .dec 3 <| .let 17 (.internal) false (.call `k [16]) <| .dec 17 <| .dec 15 <| .ret 14 }
#guard factsRunP [gFree, kTail, cousinInc] [.ctor 1 [.box 1] [], .ctor 1 [.box 5, .box 0] []] == "ok"
def oneRead : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .inc 4 1 <|
      .inc 2 1 <| .dec 0 <| .let 6 (.internal) false (.call `g [2]) <| .dec 6 <| .ret 4 }
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, oneRead] }).prog.decls.map fun d => (d.name, d.assumed, d.frees, passesEnsured d)) ==
  [(`g, [0], [0], false), (`f, [0], [0], true)]
#guard factsRunP [gFree, oneRead] [list3] == "ok"
def oneReadCell : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some { unique := true } }, { x := 1, tl := objL, mode := some { unique := true } }], ret := .internal
    body := .let 2 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 1)]) <| .let 3 (.internal) false (.ctor 1 1 0 0 [(.obj 0, 2)]) <|
      .let 12 (.internal) false (.proj (.obj 0) 3) <| .let 14 (.internal) false (.proj (.obj 0) 12) <| .inc 14 1 <|
      .inc 12 1 <| .dec 3 <| .let 17 (.internal) false (.call `g [12]) <| .dec 17 <| .ret 14 }
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, oneReadCell] }).prog.decls.map fun d => (d.name, d.assumed, d.frees)) == [(`g, [0], [0]), (`f, [0, 1], [3])]
#guard factsRunP [gFree, oneReadCell] [.ctor 1 [.box 1] [], .ctor 1 [.box 5, .box 0] []] == "ok"

def lateRead : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .inc 4 1 <|
      .let 3 (.internal) false (.proj (.obj 1) 0) <| .inc 3 1 <| .inc 2 1 <| .dec 0 <| .let 6 (.internal) false (.call `g [2]) <| .dec 6 <| .dec 3 <| .ret 4 }
#guard factsRunP [gFree, lateRead] [list3] == "ok"

def mk3 : Decl := { name := `mk3, formals := [{ x := 0, tl := .internal, borrowed := true }], ret := .internal, rmode := { comps := [true, false, false] }
                    body := .let 1 Place.TL.nat false (.lit (.nat 7)) <| .let 2 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 1)]) <| .inc 0 1 <|
                      .let 4 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 2), (.obj 1, 0)]) <| .ret 4 }
def innerShared : Decl :=
  { name := `f, formals := [{ x := 9, tl := .u8 }], ret := .internal
    body := .let 1 Place.TL.nat false (.lit (.nat 7)) <| .let 3 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 1), (.obj 1, 1)]) <|
      .let 4 (.internal) false (.call `mk3 [3]) <| .let 5 (.internal) false (.proj (.obj 1) 4) <| .inc 5 1 <| .dec 4 <|
      .let 6 (.internal) false (.call `g [5]) <| .dec 6 <| .ret 3 }
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, mk3, innerShared] }).prog.decls.map fun d => (d.name, d.assumed, d.frees, passesEnsured d)) ==
  [(`g, [0], [0], false), (`mk3, [], [], false), (`f, [], [4], true)]
#guard factsRunP [gFree, mk3, innerShared] [.int 0] == "ok"
def mk3c : Decl := { name := `mk3c, formals := [{ x := 9, tl := .u8 }], ret := .internal, rmode := { comps := [false, true, false] }
                     body := .let 1 Place.TL.nat false (.lit (.nat 7)) <| .let 2 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 1)]) <|
                       .let 3 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 2), (.obj 1, 1)]) <|
                       .let 4 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 1), (.obj 1, 3)]) <| .ret 4 }
def innerOwn : Decl :=
  { name := `f, formals := [{ x := 9, tl := .u8 }], ret := .internal
    body := .let 4 (.internal) false (.call `mk3c [9]) <| .let 5 (.internal) false (.proj (.obj 1) 4) <| .inc 5 1 <| .dec 4 <|
      .let 6 (.internal) false (.call `g [5]) <| .ret 6 }
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, mk3c, innerOwn] }).prog.decls.map fun d => (d.name, d.assumed, d.frees)) ==
  [(`g, [0], [0]), (`mk3c, [], []), (`f, [], [4])]
#guard factsRunP [gFree, mk3c, innerOwn] [.int 0] == "ok"

def kComp : Decl := { name := `k, formals := [{ x := 0, tl := objL, mode := some { comps := [true, false] } }], ret := .internal
                      body := .let 1 (.internal) false (.proj (.obj 0) 0) <| .inc 1 1 <| .dec 0 <| .let 2 (.internal) false (.call `g [1]) <| .ret 2 }
def meetDeep : Decl :=
  { name := `f, formals := [{ x := 1, tl := .u8 }], ret := .internal
    body :=
      .let 3 Place.TL.nat false (.lit (.nat 7)) <| .let 4 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 3)]) <| .let 30 Place.TL.nat false (.lit (.nat 1)) <|
      .let 5 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 4), (.obj 1, 30)]) <| .let 6 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 5)]) <|
      .let 7 (.internal) false (.proj (.obj 0) 6) <|
      .jp 10 [] { free := [(6, [([], 1)]), (7, [([], 0)])] }
        (.let 8 (.internal) false (.proj (.obj 0) 6) <| .let 9 (.internal) false (.proj (.obj 0) 8) <| .inc 9 1 <| .inc 7 1 <| .dec 6 <|
          .let 20 (.internal) false (.call `k [7]) <| .dec 20 <| .ret 9)
        (.cases 1 [(0, .jmp 10 []), (1, .jmp 10 [])] none) }
#guard (RcCheck.program { ldata := [listData, pairData], decls := [gFree, kComp, meetDeep] }).isEmpty
#guard ((Unique.facts { ldata := [listData, pairData], decls := [gFree, kComp, meetDeep] }).prog.decls.map fun d => (d.name, d.assumed, d.acomps, passesEnsured d)) ==
  [(`g, [0], [], false), (`k, [], [], true), (`f, [], [], false)]
#guard factsRunP [gFree, kComp, meetDeep] [.int 0] == "ok" && factsRunP [gFree, kComp, meetDeep] [.int 1] == "ok"

def settleCx (tags : List (Var × Nat) := []) : Unique.Ctx :=
  { p := { ldata := [listData, pairData], decls := [] }, d := { name := `f, formals := [], ret := .internal, body := .ret 0 },
    rc := { objs := {}, unowned := {}, masks := {}, consts := {} }, userBorrow := [], retains := {},
    tags := tags.foldl (fun m (x, t) => m.insert x t) {} }
def settleMap (l : List (Var × Unique.St)) : Std.HashMap Var Unique.St := l.foldl (fun m (x, s) => m.insert x s) {}
def settleShow (m : Option (Std.HashMap Var Unique.St)) : List (Var × String) :=
  match m with
  | some m => (m.toList.map fun (x, s) => (x, Unique.shape s)).mergeSort (fun a b => a.1 ≤ b.1)
  | none => []
def settleO : Unique.Origin := { id := .call, node := 0, what := "" }
def settleQ : Std.HashMap Var Unique.St :=
  settleMap [(1, .uniq none [(0, .uniq none [(0, .uniq none [])])]), (2, .pend 1 0 none [(0, .uniq none [])] settleO), (3, .pend 2 0 none [] settleO)]
#guard settleShow (Unique.meetPlain settleCx [(1, settleQ), (2, settleQ)]) == [(1, "u(0:u())"), (2, "p1.0()"), (3, "p2.0()")]
#guard settleShow (Unique.meetMaps settleCx (fun _ => true) [(1, settleQ), (2, settleQ)]) ==
  [(1, "u(0:u(0:s))"), (2, "p1.0(0:s)"), (3, "s")]
#guard settleShow (Unique.meetMaps settleCx (fun x => x != 3) [(1, settleQ), (2, settleQ)]) == [(1, "u(0:u())"), (2, "p1.0()")]
def settleT : Std.HashMap Var Unique.St :=
  let sp : Unique.Spine := [(0, [0, 1]), (1, [])]
  settleMap [(1, .uniq (some sp) []), (2, .pend 1 0 (some sp) [] settleO)]
#guard settleShow (Unique.meetMaps settleCx (fun x => x != 2) [(1, settleT), (2, settleT)]) ==
  [(1, "u*0[0;1;]1[]()")]
#guard settleShow (Unique.meetMaps settleCx (fun _ => true) [(1, settleT), (2, settleT)]) ==
  [(1, "u*0[0;1;]1[](0:s)"), (2, "s")]
#guard settleShow (Unique.meetMaps (settleCx [(1, 0)]) (fun _ => true) [(1, settleT), (2, settleT)]) ==
  [(1, "u*0[0;1;]1[]()"), (2, "p1.0*0[0;1;]1[]()")]

def cmpDead : Decl :=
  { name := `f, formals := [{ x := 0, tl := .internal }], ret := .internal
    body := .let 1 Place.TL.nat false (.lit (.nat 5)) <| .let 2 (.u8) false (.natCmp .lt 0 1 true) <| .dec 0 <| .let 3 Place.TL.nat false (.lit (.nat 0)) <|
      .cases 2 [(1, .ret 0), (0, .ret 3)] none }
def cmpAlive : Decl :=
  { cmpDead with
    body := .let 1 Place.TL.nat false (.lit (.nat 5)) <| .let 2 (.u8) false (.natCmp .lt 0 1 true) <| .let 3 Place.TL.nat false (.lit (.nat 0)) <|
      .cases 2 [(1, .ret 0), (0, .dec 0 <| .ret 3)] none }
#guard (RcCheck.program { ldata := [listData, pairData], decls := [cmpDead] }).map (·.2) == #["ret x_0 takes a reference of x_0, which holds none"]
#guard (RcCheck.program { ldata := [listData, pairData], decls := [cmpAlive] }).isEmpty

def deepKept : Decl :=
  { name := `f, formals := [{ x := 0, tl := objL, mode := some listSp }], ret := .internal
    body := .let 2 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.proj (.obj 1) 2) <| .let 5 (.internal) false (.call `keep [4]) <|
      .let 6 (.internal) false (.call `k2 [0]) <| .dec 6 <| .ret 5 }
#guard (RcCheck.program { ldata := [listData, pairData], decls := [gFree, kTail, kTail2, keep, deepKept] }).isEmpty
#guard factsRunP [gFree, kTail, kTail2, keep, deepKept] [list3] == "ok"

private def arrayTL := Place.TL.stated (.app ``Array [] [.u64Ty]) arr

private def arrayFields := Place.TL.stated (.app `Fields [] [])
  (.struct (.lean (.app `Fields [] [])) (Layout.structRec 0 [(.obj 1, arr), (.obj 0, arr)] none [1]))

private def boxAndUpdate (i : Nat) (early slot : Bool) : Code :=
  let box := Code.let 4 .internal false (.conv { src := arrayFields.lay, dst := .obj, slot } 3)
  let read := Code.let 5 arrayTL false (.field i 3)
  let update := Code.inc 5 1 <| .dec 3 <| .let 6 arrayTL false (.op (.arr .push .u64) [5, 0]) <|
    .let 7 .internal false (.ctor 0 2 0 0 [(.obj 0, 4), (.obj 1, 6)]) <| .ret 7
  .let 1 arrayTL false (.op (.arr .mkEmpty .u64) [0]) <|
    .let 2 arrayTL false (.op (.arr .mkEmpty .u64) [0]) <|
    .let 3 arrayFields false (.mk [1, 2]) <|
    if early then read (box update) else box (read update)

#guard uniqOf (boxAndUpdate 0 false false) == []
#guard uniqOf (boxAndUpdate 0 true false) == []
#guard uniqOf (boxAndUpdate 1 false false) == [5]
#guard uniqOf (boxAndUpdate 1 false true) == []

private def unboxAndUpdate (move : Bool) : Code :=
  let k := Code.let 5 arrayTL false (.field 0 4) <| .inc 5 1 <| .dec 4 <|
    .let 6 arrayTL false (.op (.arr .push .u64) [5, 10]) <|
    if move then .ret 6 else .let 7 .internal false (.ctor 0 2 0 0 [(.obj 0, 3), (.obj 1, 6)]) (.ret 7)
  .let 9 Place.TL.nat false (.lit (.nat 0)) <|
    .let 10 (.stated .u64Ty .u64) false (.lit (.int .u64 1)) <|
    .let 1 arrayTL false (.op (.arr .mkEmpty .u64) [9]) <|
    .let 8 arrayTL false (.op (.arr .mkEmpty .u64) [9]) <|
    .let 2 .internal false (.conv { src := arr, dst := .obj } 8) <| .dec 8 <|
    .let 3 .internal false (.ctor 0 2 0 0 [(.obj 0, 2), (.obj 1, 1)]) <|
    .let 4 arrayFields false (.conv { src := .obj, dst := arrayFields.lay } 3) <|
    if move then .dec 3 k else k

#guard uniqOf (unboxAndUpdate false) == []
#guard uniqOf (unboxAndUpdate true) == [5]

private def deferredC (k : Code) : String :=
  let p := (prog k).mapDecls fun d => { d with ret := arrayTL }
  let p := DeclFacts.program .lp64 (Unique.facts p).prog
  let items := EmitC.cItems (fun n => .ok n.toString) p { defer := [("f", 0)], opts.certify := true }
  String.join ((items.toOption.getD []).map C.Item.print)

#guard
  let c := deferredC (unboxAndUpdate true)
  c.contains "_unboxm(x_3)" && c.contains "hpl_cert_excl(x_5," && !c.contains "hpl_dec_defer(x_3)"

private def projectAndRelease : Code :=
  .let 6 Place.TL.nat false (.lit (.nat 0)) <|
    .let 1 arrayTL false (.op (.arr .mkEmpty .u64) [6]) <|
    .let 2 .internal false (.ctor 0 1 1 0 [(.obj 0, 1), (.usize 1, 0)]) <|
    .let 3 arrayTL false (.proj (.obj 0) 2) <| .inc 3 1 <|
    .let 4 .usize false (.proj (.usize 1) 2) <| .dec 2 <|
    .let 5 .internal false (.ctor 0 1 1 0 [(.obj 0, 6), (.usize 1, 4)]) <| .dec 5 <| .ret 3

#guard
  let c := deferredC projectAndRelease
  c.contains "lean_dec_ref_known(x_2, 1)" && c.contains "hpl_dec_defer(x_5)"

private def convertArray (e : Ty) : Code :=
  let a := Place.TL.stated .anyTy (.arr e)
  .let 1 a false (.op (.arr .mkEmpty e) [0]) <|
    .let 2 .internal false (.conv { src := a.lay, dst := .obj } 1) <|
    .let 3 a false (.op (.arr .pop e) [1]) <|
    .let 4 .internal false (.ctor 0 2 0 0 [(.obj 0, 2), (.obj 1, 3)]) <| .ret 4

#guard uniqOf (convertArray .obj) == []
#guard uniqOf (convertArray .u64) == [1]

private def convertProjection : Code :=
  let a := Place.TL.stated .anyTy (.arr .obj)
  let r := Place.TL.stated .anyTy (.struct (.lean .anyTy) (Layout.structRec 0 [(.obj 0, a.lay)]))
  .let 1 a false (.op (.arr .mkEmpty .obj) [0]) <|
    .let 2 r false (.mk [1]) <|
    .let 3 a false (.field 0 2) <|
    .let 4 .internal false (.conv { src := a.lay, dst := .obj } 3) <|
    .let 5 a false (.field 0 2) <| .inc 5 1 <| .dec 2 <|
    .let 6 a false (.op (.arr .pop .obj) [5]) <|
    .let 7 .internal false (.ctor 0 2 0 0 [(.obj 0, 4), (.obj 1, 6)]) <| .ret 7

#guard uniqOf convertProjection == []
