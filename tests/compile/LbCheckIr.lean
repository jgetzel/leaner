import Leaner.Annot.Expect
import Hpl.Check.LbCheck
import Hpl.Sem.Interp
open Hpl

@[expect elab]
def lbT : Ty := .struct .lb (Layout.structRec 0 [(.obj 0, .obj), (.usize 1, .usize)])
def g : Decl :=
  { name := `g, formals := [{ x := 0, tl := ((.stated .lbFrameTy lbT)) }, { x := 1, tl := (.internal) }], ret := (.internal),
    body := .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [0, 1]) (.let 3 (.internal) false (.op (.lb .done) [2]) (.ret 3)) }
def f : Decl :=
  { name := `f, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) (.let 2 (.internal) false (.call `g [1, 0]) (.ret 2)) }
def h : Decl :=
  { name := `h, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.lit (.static (.ctor 1 [.scalar 1, .scalar 0]))) (.let 2 (.internal) false (.call `g [1, 0]) (.ret 2)) }
def p : Decl := { name := `p, formals := [{ x := 0, tl := (.internal) }], ret := (.internal), body := .let 1 (.internal) false (.pap `g "g" 2 []) (.ret 1) }
def k : Decl :=
  { name := `k, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 (.internal) false (.op (.lb .hole) []) <|
      .let 3 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 2)]) <| .let 4 (.usize) false (.lit (.int .usize 1)) <|
      .let 5 ((.stated .lbFrameTy lbT)) false (.op (.lb .link) [1, 3, 4]) <| .let 6 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 0)]) <|
      .let 7 ((.stated .lbFrameTy lbT)) false (.op (.lb .link) [5, 6, 4]) <| .let 8 (.internal) false (.op (.lb .fin) [7, 0]) (.ret 8) }
def j : Decl :=
  { name := `j, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .jp 1 [(9, ((.stated .lbFrameTy lbT)))] {} (.let 3 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [9, 0]) (.let 4 (.internal) false (.op (.lb .done) [3]) (.ret 4))) <|
      .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) (.cases 0 [(0, .jmp 1 [2]), (1, .jmp 1 [2])] none) }
def jBad : Decl :=
  { j with
    name := `jBad
    body := .jp 1 [(9, ((.stated .lbFrameTy lbT)))] {} (.let 3 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [9, 0]) (.let 4 (.internal) false (.op (.lb .done) [3]) (.ret 4))) <|
      .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) (.cases 0 [(0, .jmp 1 [2]), (1, .jmp 1 [0])] none) }
def o : Decl :=
  { name := `o, formals := [{ x := 0, tl := ((.stated .lbFrameTy lbT)) }, { x := 1, tl := (.internal) }], ret := ((.stated .lbFrameTy lbT)), body := .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [0, 1]) (.ret 2) }
def q : Decl :=
  { name := `q, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 ((.stated .lbFrameTy lbT)) false (.call `o [1, 0]) <| .let 3 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [2, 0]) <|
      .let 4 (.internal) false (.op (.lb .done) [3]) (.ret 4) }

def fns (ds : List Decl) : List Lean.Name := ((LbCheck.program { decls := ds }).toList.map (·.1)).eraseDups

#guard fns [g, f] == []
#guard fns [g, f, h] == [`g]
#guard fns [g, f, p] == [`g]
#guard fns [k] == [`k]
#guard (LbCheck.program { decls := [k] }).toList.map (·.2) == ["_hpl_lb_link: cell x_6 is a constructor with no field bound by _hpl_lb_hole in this function"]
#guard fns [j] == []
#guard fns [jBad] == [`jBad]
#guard fns [o, q] == []
#guard fns [o, q, { o with name := `o2, body := .ret 1 }, { q with name := `q2, body := .let 2 ((.stated .lbFrameTy lbT)) false (.call `o2 [0, 0]) (.let 3 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [2, 0]) (.ret 3)) }] == [`q2]
#guard (LbCheck.program { decls := [o, q, { o with name := `o2, body := .ret 1 }, { q with name := `q2, body := .let 2 ((.stated .lbFrameTy lbT)) false (.call `o2 [0, 0]) (.let 3 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [2, 0]) (.ret 3)) }] }).toList.map (·.2)
  == ["_hpl_lb_snoc: builder x_2 is the result of o2, not a builder on every return", "builder x_3 is read by ret"]
#guard LbCheck.users { decls := [g, f, h, p, k] } == 3

open Interp in
def lbP (o : LbOp) (args : List Val) (counted := false) : M Val := lbPrim o counted args

def lbRes (m : Interp.M Interp.Val) (ok : Interp.Val → Interp.St → Bool := fun _ _ => true) : Nat :=
  match m.run {} with
  | .ok (v, st) => if ok v st then 0 else 2
  | .error (.bug _) => 1
  | .error _ => 2

open Interp in
def objAt (st : St) (v : Val) : Option Obj := match v with
  | .ref a => st.heap[a]?.map (·.obj)
  | _ => none

open Interp in
def snocs (done counted : Bool) : M Val := do
  let b ← lbP .new []
  let b ← lbP .snoc [b, .box 7] counted
  let b ← lbP .snoc [b, .box 8] counted
  if done then lbP .done [b] counted else pure b

open Interp in
def isList78 (last : Val → Bool) (v : Val) (st : St) : Bool :=
  match objAt st v with
  | some (.ctor 1 os _) => os.size == 2 && (os[0]? matches some (Interp.Val.box 7)) && match os[1]? with
    | some t => (match objAt st t with
      | some (.ctor 1 os' _) => os'.size == 2 && (os'[0]? matches some (Interp.Val.box 8)) && (os'[1]?.any last)
      | _ => false)
    | none => false
  | _ => false

#guard lbRes (snocs true false) (isList78 (· matches .box 0)) == 0
#guard lbRes (snocs true true) (isList78 (· matches .box 0)) == 0
#guard lbRes (snocs false false) (isList78 Interp.Val.isHole) == 0
#guard lbRes (do let l ← snocs true false; lbP .snoc [l, .box 9]) == 1
#guard lbRes (do let l ← snocs true false; lbP .done [l]) == 1
#guard lbRes (do let l ← Interp.mkStatic (.ctor 1 [.scalar 1, .scalar 0]); lbP .snoc [l, .box 9]) == 1
#guard lbRes (do let l ← Interp.mkStatic (.ctor 1 [.scalar 1, .scalar 0]); lbP .snoc [l, .box 9] true) == 1

open Interp in
def linkFin (tl : M Val) : M Val := do
  let h ← tl
  let c ← alloc (.ctor 1 #[.box 7, h] .empty)
  let b ← lbP .link [.box 0, c, .int 1]
  lbP .fin [b, .box 0]

#guard lbRes (linkFin (lbP .hole [])) (fun v st => match objAt st v with
  | some (.ctor 1 os _) => (os[0]? matches some (Interp.Val.box 7)) && (os[1]? matches some (Interp.Val.box 0))
  | _ => false) == 0
#guard lbRes (linkFin (pure (.box 0))) == 1
open Interp in
#guard lbRes (do
  let b ← lbP .link [.box 0, ← alloc (.ctor 1 #[.box 7, ← lbP .hole []] .empty), .int 1]
  let s ← mkStatic (.ctor 1 [.scalar 1, .scalar 0])
  let b ← lbP .link [b, s, .int 1]
  lbP .fin [b, .box 0]) == 1

def badBuilder : Decl :=
  { name := `badBuilder, formals := [], ret := .internal
    body := .let 0 (.internal) false (.op (.lb .hole) []) <|
      .let 1 (.internal) false (.op (.lb .done) [0]) (.ret 1) }

#guard (LbCheck.program { decls := [badBuilder] }).toList.map (·.2) ==
  ["_hpl_lb_done: builder x_0 is the result of _hpl_lb_hole, not a builder on every return",
   "hole x_0 is read by _hpl_lb_done"]
