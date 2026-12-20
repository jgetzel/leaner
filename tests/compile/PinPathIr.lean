import Leaner.Annot.Expect
import Hpl.Pass.Unbox.Analysis
open Hpl

@[expect elab]
def hit : Code → Bool
  | .let _ _ _ (.prim `ext _) _ => true
  | _ => false

def own (x : Var) : Bool := x < 10

def cv (y : Var) : Expr := .unbox (.arr .u64) (Operand.of y)

def branchSrc : Code :=
  .cases 1 [(0, .let 2 (.internal) false (.prim `ext [0]) (.let 3 (.internal) false (.call `f [0, 2]) (.ret 3)))]
    (some (.let 4 (.internal) false (.call `f [0, 1]) (.ret 4)))
def branchBody : Code :=
  .cases 1 [(0, .let 11 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 2 (.internal) false (.prim `ext [11]) (.let 3 (.internal) false (.call `f [11, 2]) (.ret 3))))]
    (some (.let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 4 (.internal) false (.call `f [10, 1]) (.ret 4))))
#guard Unbox.convSites own (Code.nodes branchBody) 10 == [4]
#guard !Unbox.pinnedOnPaths hit own branchSrc (Code.nodes branchBody) 10
#guard Unbox.pinnedOnPaths hit own branchSrc (Code.nodes branchBody) 11

def sharedSrc : Code :=
  .cases 1 [(0, .let 2 (.internal) false (.prim `ext [0]) (.ret 2))] (some (.let 4 (.internal) false (.call `f [0, 1]) (.ret 4)))
def sharedBody : Code :=
  .let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) <| .cases 1 [(0, .let 2 (.internal) false (.prim `ext [10]) (.ret 2))] (some (.let 4 (.internal) false (.call `f [10, 1]) (.ret 4)))
#guard !Unbox.pinnedOnPaths hit own sharedSrc (Code.nodes sharedBody) 10

def readSrc : Code :=
  .cases 1 [(0, .let 2 (.internal) false (.prim `ext [0]) (.ret 2))] (some (.let 4 (.internal) false (.proj (.obj 0) 0) (.ret 4)))
def readBody : Code :=
  .let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) <| .cases 1 [(0, .let 2 (.internal) false (.prim `ext [10]) (.ret 2))] (some (.let 4 (.internal) false (.field 0 10) (.ret 4)))
#guard Unbox.convSites own (Code.nodes readBody) 10 == [4, 2] || Unbox.convSites own (Code.nodes readBody) 10 == [2, 4]
#guard !Unbox.pinnedOnPaths hit own readSrc (Code.nodes readBody) 10

def afterSrc : Code := .let 4 (.internal) false (.call `f [0, 1]) (.let 5 (.internal) false (.prim `ext [0]) (.ret 5))
def afterBody : Code :=
  .let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) <| .let 4 (.internal) false (.call `f [10, 1]) <| .let 11 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 5 (.internal) false (.prim `ext [11]) (.ret 5))
#guard Unbox.pinnedOnPaths hit own afterSrc (Code.nodes afterBody) 10

def aboveSrc : Code :=
  .let 2 (.internal) false (.prim `ext [0]) <| .cases 1 [(0, .ret 2)] (some (.let 4 (.internal) false (.call `f [0, 1]) (.ret 4)))
def aboveBody : Code :=
  .let 11 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) <| .let 2 (.internal) false (.prim `ext [11]) <|
    .cases 1 [(0, .ret 2)] (some (.let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 4 (.internal) false (.call `f [10, 1]) (.ret 4))))
#guard Unbox.pinnedOnPaths hit own aboveSrc (Code.nodes aboveBody) 10

def jpSrc : Code :=
  .jp 1 [(6, .internal)] {} (.let 7 (.internal) false (.prim `ext [0]) (.ret 7)) <| .let 4 (.internal) false (.call `f [0, 1]) (.jmp 1 [4])
def jpBody : Code :=
  .jp 1 [(6, .internal)] {} (.let 11 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 7 (.internal) false (.prim `ext [11]) (.ret 7))) <|
    .let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 4 (.internal) false (.call `f [10, 1]) (.jmp 1 [4]))
#guard Unbox.pinnedOnPaths hit own jpSrc (Code.nodes jpBody) 10

def jpHalfSrc : Code :=
  .jp 1 [(6, .internal)] {} (.let 7 (.internal) false (.prim `ext [0]) (.ret 7)) <| .let 4 (.internal) false (.call `f [0, 1]) <|
    .cases 1 [(0, .jmp 1 [4])] (some (.ret 4))
def jpHalfBody : Code :=
  .jp 1 [(6, .internal)] {} (.let 11 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.let 7 (.internal) false (.prim `ext [11]) (.ret 7))) <|
    .let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) <| .let 4 (.internal) false (.call `f [10, 1]) <| .cases 1 [(0, .jmp 1 [4])] (some (.ret 4))
#guard !Unbox.pinnedOnPaths hit own jpHalfSrc (Code.nodes jpHalfBody) 10

def retBody : Code := .let 10 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (cv 0) (.ret 10)
#guard Unbox.convSites own (Code.nodes retBody) 10 == []
#guard Unbox.pinnedOnPaths hit own branchSrc (Code.nodes retBody) 10

#guard Unbox.allPaths hit {} (.cases 1 [(0, .unreachable)] (some (.let 2 (.internal) false (.prim `ext [0]) (.ret 2))))
#guard !Unbox.allPaths hit {} (.cases 1 [(0, .ret 0)] (some (.let 2 (.internal) false (.prim `ext [0]) (.ret 2))))

namespace Positions

def arr : Ty := .arr .u64
def key : Ty.Lean := .app ``Array [] [.u64Ty]
def tl : Place.TL := .stated key .obj
def flat : Place.TL := .stated key arr
def keys : Std.HashMap Var Ty.Lean := (List.range 20).foldl (fun m x => m.insert x key) {}

def demand (ps : List Ty) (r : Ty := .obj) : Var → Option Unbox.FlatSignature :=
  fun z => if z == 3 then some (`mixed, ps, r) else none

def pin (src : Var) (c : Code) (ps : List Ty := [arr, .obj]) (r : Ty := .obj) : Bool :=
  (Unbox.pinnedValue? (demand ps r) key arr keys src (some 10) c).isSome

def box (x : Var) (k : Code) : Code := .let 10 tl false (.box arr (.of x)) k
def call (ys : List Operand) (k : Code) : Code := .let 3 flat false (.prim `mixed ys) k

#guard !pin 1 (box 1 (call [0, 10] (.ret 3)))
#guard pin 1 (box 1 (call [1, 10] (.ret 3)))
#guard !pin 1 (box 1 (call [1, 10] (.ret 3))) [.arr .u32, .obj]
#guard !pin 1 (box 1 (call [0, 10] (.ret 3))) [.obj, .obj] arr
#guard pin 3 (call [0, 1] (box 3 (.ret 10))) [.obj, .obj] arr
#guard !pin 3 (call [0, 1] (box 3 (.ret 10)))
#guard pin 1 (.let 2 flat false (.var 1) (call [2, 0] (box 1 (.ret 10))))
#guard !pin 1 (box 1 (.cases 0 [(0, call [1, 10] (.ret 3))] (some (.ret 10))))
#guard pin 1 (.cases 0 [(0, box 1 (call [1, 10] (.ret 3)))] (some (.ret 0)))

def forward (x : Operand) : Code :=
  .jp 4 [(5, flat), (6, flat)] {} (call [6, 5] (.ret 3)) (box 1 (.jmp 4 [0, x]))

#guard pin 1 (forward 1)
#guard !pin 1 (forward 0)
#guard !pin 1 (forward { var := 1, cast := some .any })
#guard (Unbox.pinnedValue? (demand [arr, .obj]) key arr (keys.erase 6) 1 (some 10) (forward 1)).isNone
#guard (Unbox.pinnedValue? (demand [arr, .obj]) .anyTy arr keys 1 none (call [1, 0] (.ret 3))).isNone
#guard Unbox.pinnedValue? (demand [arr, .obj]) key arr keys 1 none (call [1, 0] (.ret 3)) == some `mixed
#guard Unbox.pinnedValue? (demand [.obj, .obj] arr) key arr keys 3 none (call [1, 0] (.ret 3)) == some `mixed

def projected (i : Nat) : Code :=
  .let 2 tl false (.ctor 0 2 0 0 [(.obj 0, 0), (.obj 1, 1)]) <|
  .let 4 flat false (.proj (.obj i) 2) <| call [4, 0] (box 1 (.ret 10))

#guard pin 1 (projected 1)
#guard !pin 1 (projected 0)

def element (i : Nat) : Code :=
  .let 2 tl false (.op (.arr .set arr) [0, 7, 1]) <|
  .let 4 flat false (.op (.arr .get arr) [2, .of i]) <| call [4, 0] (box 1 (.ret 10))

#guard pin 1 (element 7)
#guard !pin 1 (element 8)
#guard !Unbox.pinKey (.app ``Array [] [.other "opaque"])
#guard !Unbox.pinKey (.app ``Array [] [.erasedTy])

def incoming (other : Operand) : Code :=
  .jp 4 [(5, flat)] {} (box 5 (.ret 10)) <|
  call [1, 0] (.cases 0 [(0, .jmp 4 [1])] (some (.jmp 4 [other])))

#guard pin 5 (incoming 1)
#guard !pin 5 (incoming 0)


end Positions

namespace Physical

def k : Ty.Lean := .app ``Array [] [.const `Pair]
def pair := Layout.structRec 0 [(.scalar 0 0 .u64, .u64), (.scalar 0 8 .u64, .u64)]
def storage (planar : Bool) : Ty :=
  .arr (.struct (.lean (.const `Pair)) (if planar then Layout.planar pair else pair))

def mandatory (planar : Bool) : Bool :=
  let body := Code.let 1 (.stated k .obj) false (.call `f [0]) (.ret 1)
  let sig := fun (_ : Var) => some (`f, [storage planar], Ty.obj)
  (Unbox.pinnedValue? sig k (storage false) {(0,k)} 0 none body).isSome

#guard mandatory false
#guard !mandatory true

end Physical
