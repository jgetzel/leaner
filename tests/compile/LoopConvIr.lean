import Leaner.Annot.Expect
import Hpl.Pass.Unbox.Loop
import Hpl.Pass.Layout
open Hpl

@[expect elab]
def loopD : Decl :=
  { name := `loop, formals := [{ x := 0, tl := (.stated (.app ``Array [] [.u64Ty]) .obj) }, { x := 1, tl := (.usize) }], ret := (.stated (.app ``Array [] [.u64Ty]) .obj), internal := true,
    body := .let 2 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.unbox (.arr .u64) 0) <|
      .cases 1 [(0, .ret 0)] (some (.let 3 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [0, 1]) (.ret 3))) }

def mainD : Decl :=
  { name := `main, formals := [{ x := 0, tl := (.stated (.app ``Array [] [.u64Ty]) .obj) }, { x := 1, tl := (.usize) }], ret := (.stated (.app ``Array [] [.u64Ty]) .obj),
    body := .let 2 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [0, 1]) <|
      .jp 1 [(3, (.stated (.app ``Array [] [.u64Ty]) .obj))] {} (.let 4 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [3, 1]) (.ret 4)) <|
      .cases 1 [(0, .jmp 1 [2]), (1, .let 5 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [2, 1]) (.jmp 1 [5]))] (some (.ret 2)) }

def otherD : Decl :=
  { name := `other, formals := [{ x := 0, tl := (.stated (.app ``Array [] [.u64Ty]) .obj) }], ret := (.stated (.app ``Array [] [.u64Ty]) .obj), body := .let 1 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.var 0) (.ret 1) }

def prog : Program := { decls := [mainD, loopD, otherD] }

def loopD' : Decl :=
  { loopD with
    formals := [{ x := 0, tl := (.stated (.app ``Array [] [.u64Ty]) .obj) }, { x := 1, tl := (.usize) }, { x := 4, tl := ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) }]
    body := .let 2 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.var 4) <|
      .cases 1 [(0, .ret 0)] (some (.let 3 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [0, 1, 4]) (.ret 3))) }

def mainD' : Decl :=
  { mainD with
    body := .let 8 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.conv (.ofPlan (.coerce (.app ``Array [] [.u64Ty]) .obj (.arr .u64) (.arg `loop 2) none)) 0) <| .let 2 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [0, 1, 8]) <|
      .jp 1 [(3, (.stated (.app ``Array [] [.u64Ty]) .obj))] {} (.let 6 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.conv (.ofPlan (.coerce (.app ``Array [] [.u64Ty]) .obj (.arr .u64) (.arg `loop 2) none)) 3) <| .let 4 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [3, 1, 6]) (.ret 4)) <|
      .cases 1 [(0, .jmp 1 [2]),
        (1, .let 7 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.conv (.ofPlan (.coerce (.app ``Array [] [.u64Ty]) .obj (.arr .u64) (.arg `loop 2) none)) 2) <| .let 5 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [2, 1, 7]) (.jmp 1 [5]))] (some (.ret 2)) }

def view (ds : List Decl) : String := reprStr (ds.map fun d => (d.name, d.params, d.ret, d.body))

#guard Layout.wtProgram prog
#guard view (Unbox.loopConversions prog).1.decls == view [mainD', loopD', otherD]
#guard (Unbox.loopConversions prog).2 == #["loopconv\tloop\tx_0\tArray (UInt64)"]
#guard Layout.wtProgram (Unbox.loopConversions prog).1

#guard match Program.ofData { decls := [mainD, loopD, loopD] } with
  | .error why => why == "two declarations are named `loop`"
  | .ok _ => false

def papD : Decl :=
  { name := `mk, formals := [{ x := 0, tl := (.stated (.app ``Array [] [.u64Ty]) .obj) }], ret := (.stated (.app ``Array [] [.u64Ty]) .obj), body := .let 1 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.pap `loop "loop" 2 [0]) (.ret 1) }
#guard view (Unbox.loopConversions { decls := [mainD, loopD, papD] }).1.decls == view [mainD, loopD, papD]

def earlyD : Decl := { loopD with
  body := .cases 1 [(0, .ret 0), (1, .let 2 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.unbox (.arr .u64) 0) (.ret 0))]
    (some (.let 3 (.stated (.app ``Array [] [.u64Ty]) .obj) false (.call `loop [0, 1]) (.ret 3))) }

def early : Program := { decls := [mainD, earlyD] }

#guard Layout.wtProgram early
#guard view (Unbox.loopConversions early).1.decls == view early.decls
#guard (Unbox.loopConversions early).2 == #[]

def arrKey : Ty.Lean := .app ``Array [] [.u64Ty]
def arrParam := Place.TL.stated arrKey .obj
def walk : Place.TL := .stated arrKey (.arr .u64)
def walked (y : Operand) (key : Ty.Lean := arrKey) : Expr := .conv (.ofPlan (.coerce key .obj (.arr .u64) .localValue none)) y

def paths (key : Ty.Lean) (exit : Code) : Decl :=
  { loopD with
    formals := [{ x := 0, tl := arrParam }, { x := 1, tl := .usize }, { x := 2, tl := arrParam }], ret := arrParam,
    body := .jp 0 [] {} (.let 3 (.stated key (.arr .u64)) false (walked 0 key) exit) <|
      .cases 1 [(0, .jmp 0 [])] (some <|
        .let 4 walk false (walked 0) <|
        .let 5 walk false (walked 2) <|
        .let 6 arrParam false (.call `loop [0, 1, 2]) (.ret 6)) }

def pathProg : Program := { decls := [paths arrKey (.ret 0)] }
#guard Layout.wtProgram pathProg
#guard Layout.wtProgram (Unbox.loopConversions pathProg).1
#guard (Unbox.loopConversions pathProg).2 == #["loopconv\tloop\tx_0\tArray (UInt64)"]
#guard (Unbox.loopConvPlan {} (paths .anyTy (.ret 0))).isNone

def records (planar : Bool) : Ty :=
  let r := Layout.structRec 0 [(.scalar 0 0 .u64, .u64), (.scalar 0 8 .u64, .u64)]
  .arr (.struct (.lean (.const `Pair)) (if planar then Layout.planar r else r))

def placements (other : Bool) : Decl :=
  let k := Ty.Lean.app ``Array [] [.const `Pair]
  let conv (t : Ty) (y : Operand) : Expr := .conv (.ofPlan (.coerce k .obj t .localValue none)) y
  { loopD with
    formals := [{ x := 0, tl := .stated k .obj }, { x := 1, tl := .usize }], ret := .stated k .obj,
    body := .let 2 (.stated k (records false)) false (conv (records false) 0) <|
      .cases 1 [(0, .ret 0)] (some <|
        .let 3 (.stated k (records other)) false (conv (records other) 0) <|
        .let 4 (.stated k .obj) false (.call `loop [0, 1]) (.ret 4)) }

#guard records true == records false
#guard (Unbox.loopConvPlan {} (placements true)).isNone
#guard (Unbox.loopConvPlan {} (placements false)).isSome
