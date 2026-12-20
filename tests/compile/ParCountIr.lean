import Leaner.Annot.Expect
import Hpl.Pass.ParCheck

open Hpl

@[expect elab]
def transfer (body : Code) : Decl :=
  { name := `transfer, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }, { x := 2, tl := .bool }], ret := .internal, body }

def forwarded (owner first : Operand) (ds : List Decl) : Bool :=
  let entry : Decl :=
    { name := `entry, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .bool }], ret := .internal
      body := .let 2 .internal false (.ctor 0 0 0 0 []) <|
        .let 3 .internal false (.call `transfer [0, 2, 1]) <|
        .let 4 .internal false (.call `transfer [owner, first, 1]) <|
        .dec 4 <| .ret 3 }
  (ParCheck.checkEntry { decls := entry :: ds } `entry false).any (·.id == .parCount)

#guard !forwarded 2 0 [transfer (.ret 0)]
#guard forwarded 0 2 [transfer (.ret 0)]
#guard !forwarded 0 2 [transfer (.ret 1)]
#guard forwarded 2 0 [transfer (.ret 1)]
#guard forwarded 2 0 []
#guard forwarded 2 0 [transfer (.cases 2 [(0, .ret 0), (1, .ret 1)] none)]
#guard forwarded 0 2 [transfer (.jp 3 [(4, .internal)] {} (.ret 4) (.jmp 3 [0]))]
#guard !forwarded 2 0 [transfer (.jp 3 [(4, .internal)] {} (.ret 4) (.jmp 3 [0]))]
#guard forwarded 2 0 [transfer (.cases 2 [(0, .ret 0)] (some (
  .let 4 .internal false (.call `transfer [1, 0, 2]) (.ret 4))))]
#guard !forwarded 2 0 [transfer (.cases 2 [(0, .ret 0)] (some (
  .let 4 .internal false (.call `transfer [0, 1, 2]) (.ret 4))))]
#guard forwarded 2 0 [transfer (.cases 2 [(0, .ret 0)] (some (
  .let 4 .internal false (.call `relay [0, 1, 2]) (.ret 4)))),
  { transfer (.let 3 .internal false (.call `transfer [1, 0, 2]) (.ret 3)) with name := `relay }]
