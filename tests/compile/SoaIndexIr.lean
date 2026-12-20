import Leaner.Annot.Expect
import Hpl.Pass.Soa

open Hpl

namespace SoaIndexIr

@[expect elab]
def reads (k : Code) : Decl := {
  name := `go, formals := [{ x := 0, tl := .nat }, { x := 1, tl := .nat }], ret := .nat
  body := .let 2 .nat false (.op (.arr .get .obj) [0, 1]) <|
    .let 3 .nat false (.field 1 2) <|
    .jp 7 [(4, .nat)] {} (.let 5 .nat false (.field 0 2) (.ret 5)) <|
    .cases 1 [(0, .let 6 .nat false (.field 1 2) <| .jmp 7 [6])]
      (some (.let 7 .nat false (.field 2 2) k)) }

#guard
  let ix := Soa.AccessIndex.of (reads (.let 8 .nat false (.call `go [7, 3]) (.ret 8)))
  ix.tails == #[[7, 3]] && ix.ops.map Prod.fst == #[2] &&
    ix.usedFields 2 {} == some [2, 0, 1] && ix.usedFields 2 {3, 7} == some [1, 0] &&
    ix.usedFields 2 {3, 5, 6, 7} == some [] && ix.usedFields 30 {} == some []

#guard
  let ks : List Code := [.ret 2, .inc 2 1 (.ret 0), .dec 2 (.ret 0), .jmp 7 [2],
    .cases 2 [] none, .let 8 .nat false (.vfield 0 1 2) (.ret 8),
    .let 8 .nat false (.call `go [2, 2]) (.ret 8)]
  ks.all fun k => ((Soa.AccessIndex.of (reads k)).usedFields 2 {3, 5, 6, 7}).isNone

end SoaIndexIr
