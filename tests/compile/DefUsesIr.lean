import Leaner.Annot.Expect
import Hpl.Front.CodeKit
import Hpl.Front.IRUtil

open Hpl

namespace DefUsesIr

@[expect elab]
def body : Code :=
  .jp 7 [(2, .nat)] {} (.inc 2 3 <| .dec 2 <| .ret 2) <|
  .cases 0 [(1, .let 3 .usize false (.call `f [1, 1]) <| .jmp 7 [3, 1])]
    (some (.let 3 .nat false (.var 1) <| .ret 3))

#guard
  let (a, ac) := body.defUses .altsFirst
  let (d, dc) := body.defUses .defaultFirst
  let (tys, tc) := Decl.binderUses { name := `f, formals := [{ x := 0, tl := .bool }, { x := 1, tl := .nat }], ret := .nat, body }
  (a[3]? matches some (Expr.var _)) && (d[3]? matches some (Expr.call `f _)) &&
    ac == dc && dc == tc && ac == Fuse.countUses {} body &&
    ([0, 1, 2, 3].map (ac.getD · 0)) == [1, 4, 3, 2] &&
    ([0, 1, 2, 3].map fun x => tys[x]?.map (·.lay)) == [some .bool, some .obj, some .obj, some .obj]

def scopes (order : Code.CaseOrder) : List (Var × List Nat) :=
  let scope : Code.Scope (List Nat) := {
    letK := fun s x _ _ => x :: s
    jpBody := fun s _ ps _ => ps.map (·.1) ++ s
    alt := fun s _ tag => tag :: s
    dflt := fun s _ _ => 9 :: s }
  body.foldScoped order scope (fun s acc c => c.useStep (fun l x => (x, s) :: l) acc) [] [] |>.reverse

#guard scopes .altsFirst == [(2, [2]), (2, [2]), (2, [2]), (0, []),
  (1, [1]), (1, [1]), (3, [3, 1]), (1, [3, 1]), (1, [9]), (3, [3, 9])]

#guard scopes .defaultFirst == [(2, [2]), (2, [2]), (2, [2]), (0, []),
  (1, [9]), (3, [3, 9]), (1, [1]), (1, [1]), (3, [3, 1]), (1, [3, 1])]

end DefUsesIr
