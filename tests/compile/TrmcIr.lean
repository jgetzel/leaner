import Leaner.Annot.Expect
import Hpl.Pass.Trmc
import Hpl.Check.LbCheck
import Hpl.Sem.Interp
open Gear
open Hpl

@[expect elab]
def lbT : Ty := lbTy

def f : Decl :=
  { name := `f, formals := [{ x := 0, tl := .internal }, { x := 1, tl := (.stated .lbFrameTy lbT) }], ret := .internal,
    body := .cases 0 [(0, .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 0]) (.ret 0)),
      (1, .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.call `f [3, 1]) <| .let 5 (.internal) false (.proj (.obj 1) 1) <|
        .let 6 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 5), (.obj 1, 4)]) (.ret 6))] none }

def g : Decl :=
  { name := `g, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 0]) <| .let 3 (.internal) false (.call `f [0, 2]) <|
      .let 4 (.internal) false (.op (.lb .done) [2]) <| .let 5 (.internal) false (.ctor 0 2 0 0 [(.obj 0, 3), (.obj 1, 4)]) (.ret 5) }

def src : Program := { decls := [f, g], exts := [] }
def tgt : Program × Array String := Trmc.program true src

#guard tgt.2.contains "trmc\tf\tf._hpl_trmc\tsites=1"

def runG (p : Program) : Except Interp.Err Interp.OV :=
  (Interp.run { decls := declMap p.decls, exts := extMap p.exts } `g
    [.ctor 1 [.box 0, .box 0] []]).result

def isOk : Except Interp.Err Interp.OV → Bool
  | .ok _ => true
  | .error _ => false

#guard isOk (runG src) && isOk (runG tgt.1)
#guard match runG src, runG tgt.1 with
  | .ok (.ctor 0 [.ctor 1 [.ctor 1 [.box 0, .box 0] [], .box 0] [], l] []), .ok (.ctor 0 [.ctor 1 [.struct [], .box 0] [], l'] []) => l == l'
  | _, _ => false

#guard (LbCheck.program src).toList == [(`f, "builder x_1 is read by a proj")]
#guard (LbCheck.program tgt.1).toList.any (· == (`f._hpl_trmc, "builder x_1 is read by a proj"))

def f' : Decl := { f with body := .cases 0 [(0, .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 0]) (.ret 0)),
  (1, .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 (.internal) false (.call `f [3, 1]) <| .let 5 (.internal) false (.var 0) <|
    .let 6 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 5), (.obj 1, 4)]) (.ret 6))] none }
def src' : Program := src.withDecls [f', g]

#guard (Trmc.program true src').2.contains "trmc\tf\tf._hpl_trmc\tsites=1"
#guard LbCheck.ok src' && LbCheck.ok (Trmc.program true src').1
#guard match runG src', runG (Trmc.program true src').1 with
  | .ok a, .ok b => a == b
  | _, _ => false

def k : Decl :=
  { name := `k, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 (.internal) false (.op (.lb .hole) []) <|
      .let 3 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 2)]) <| .let 4 (.usize) false (.lit (.int .usize 1)) <|
      .let 5 ((.stated .lbFrameTy lbT)) false (.op (.lb .link) [1, 3, 4]) <| .let 6 (.internal) false (.proj (.obj 1) 3) <| .let 7 (.internal) false (.call `k [2]) <|
      .let 8 (.internal) false (.op (.lb .fin) [5, 6]) (.ret 8) }

#guard (LbCheck.program { decls := [k] }).toList ==
  [(`k, "cell x_3 (a constructor with a hole) is read by a proj"), (`k, "hole x_2 is read by k")]

private def recursiveDecl (n : Lean.Name) : Decl := {
  name := n, formals := [{ x := 0, tl := .internal }], ret := .internal
  body := .cases 0 [(0, .ret 0)] <| some <|
    .let 1 .internal false (.proj (.obj 0) 0) <|
    .let 2 .internal false (.call n [1]) <|
    .let 3 .internal false (.ctor 0 1 0 0 [(.obj 0, 2)]) (.ret 3) }

private def mixed : Program := {
  decls := [recursiveDecl `a, g, recursiveDecl `b, f', { g with name := `b._hpl_trmc }] }

#guard (Trmc.entries true mixed {} (Fresh.names mixed)) == [`a, `f]
#guard (Trmc.program true mixed).2 == #[
  "trmc\ta\ta._hpl_trmc\tsites=1",
  "trmc\tb\tkept\ta function has the name of its loop",
  "trmc\tf\tf._hpl_trmc\tsites=1"]
#guard match (Trmc.program true mixed).1.decls with
  | [a, aLoop, caller, b, entry, fLoop, collision] =>
    [a, aLoop, caller, b, entry, fLoop, collision].map (·.name) ==
      [`a, `a._hpl_trmc, `g, `b, `f, `f._hpl_trmc, `b._hpl_trmc] &&
    caller.body.callsTo `f._hpl_trmc && b.body.callsTo `b && !b.body.callsTo `b._hpl_trmc
  | _ => false
