import Leaner.Annot.Expect
import Hpl.Pass.Fold
import Hpl.Driver.RepReport

open Hpl

namespace FoldEndpointKeysIr

@[expect elab]
def projected (key : Ty.Lean) : Decl :=
  { name := `first, made := [(`base, .fast)], formals := [{ x := 0, tl := .stated (.listOf key) .obj }], ret := .usize
    body := .let 1 (.stated key .obj) false (.proj (.obj 0) 0) <|
      .let 2 .usize false (.natSmall .usize 1) (.ret 2) }

def joined (key : Ty.Lean) : Decl :=
  let t := Place.TL.stated (.bounded .word key) .usize
  let r := Place.TL.stated key .obj
  { name := `first, made := [(`base, .fast)], formals := [{ x := 0, tl := t }], ret := r
    body := .jp 0 [(1, t)] {} (.let 2 r false (.natBox 1) (.ret 2)) (.jmp 0 [0]) }

def boxed (key : Ty.Lean) : Decl :=
  let r := Place.TL.stated key .obj
  { name := `first, made := [(`base, .fast)], formals := [], ret := r
    body := .let 1 (.stated key .u8) false (.lit (.int .u8 1)) <|
      .let 2 r false (.box .u8 1) (.ret 2) }

def plans (p : Program) := (p.decls.flatMap (Rep.events (.of p))).map (·.plan)

def preserved (a b : Decl) : Bool :=
  let b := { b with name := `second }
  let expected : Program := { decls := [a, b] }
  let actual := (Fold.merge { decls := [a, b, { a with name := `copy }] } (fun _ => false)).1
  let kinds (p : Program) := (RepReport.conversionRows "final" p).map (·.kind)
  actual.decls.map (·.name) == [`first, `second] && plans actual == plans expected &&
    kinds actual == kinds expected && (kinds actual).count "convSite" == 2 &&
    !(kinds actual).any (["convChanged", "convInvalid"].contains ·)

#guard preserved (projected .anyTy) (projected .natTy)
#guard preserved (joined .anyTy) (joined .natTy)
#guard preserved (boxed (.const ``Bool)) (boxed (.const ``Ordering))

end FoldEndpointKeysIr
