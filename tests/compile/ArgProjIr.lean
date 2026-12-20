import Leaner.Annot.Expect
import Hpl.Pass.ArgProj

open Hpl

@[expect elab]
def fields : Decl := {
  name := `fields, formals := [{ x := 0, tl := .internal, borrowed := true }], ret := .internal
  body := .let 1 .internal false (.proj (.obj 2) 0) <|
    .let 2 .internal false (.proj (.obj 1) 0) <|
    .let 3 .internal false (.proj (.obj 0) 0) <|
    .let 4 .internal false (.proj (.obj 1) 0) <|
    .let 5 .internal false (.ctor 0 3 0 0 [(.obj 0, 2), (.obj 1, 3), (.obj 2, 4)]) (.ret 5) }

private def loop (n : Lean.Name) (arg : Operand) : Decl := {
  name := n, formals := [{ x := 0, tl := .internal }], ret := .internal
  body := .let 1 .internal false (.proj (.obj 0) 0) <|
    .cases 1 [(0, .let 2 .internal false (.call n [0]) (.ret 2))]
      (some (.let 3 .internal false (.call n [arg]) (.ret 3))) }

private def p : Program := {
  decls := [fields, loop `changed 1, loop `stable 0]
  taken := [`fields._hpl_pa, .num `fields._hpl_pa 1] }

#guard match ArgProj.makeCopies true (fun _ => true) p p.decls with
  | [(`fields, f, [(0, [a, b])], fs), (`stable, g, [(0, [c])], gs)] =>
    f.name == .num `fields._hpl_pa 2 && f.params.map Prod.fst == [2, 3] && f.borrowed == [2, 3] &&
    a.slot == .obj 1 && b.slot == .obj 0 && !a.held && !b.held &&
    fs.getD 0 [] == [(.obj 1, 2, none), (.obj 0, 3, none)] &&
    g.name == `stable._hpl_pa && g.params.map Prod.fst == [1] &&
    c.slot == .obj 0 && c.held && gs.getD 0 [] == [(.obj 0, 1, none)]
  | _ => false

private def recursiveArg : Decl := {
  name := `recursiveArg, formals := [{ x := 0, tl := .internal }], ret := .internal
  body := .let 1 .internal false (.call `recursiveArg [0]) (.ret 1) }

#guard
  let caller := { recursiveArg with name := `caller }
  let (q, copies, _) := ArgProj.programC true { decls := [recursiveArg, caller] } (fun _ => false)
  (q.decls.any fun d => d.name == `recursiveArg._hpl_pa && d.params.isEmpty) &&
    copies.contains `recursiveArg
