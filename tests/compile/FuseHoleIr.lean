import Leaner.Annot.Expect
import Hpl.Pass.Fuse.Emit
import Hpl.Pass.Fuse.Program
import Hpl.Sem.Interp
open Hpl

@[expect elab]
def lbT : Ty := lbTy

def P : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }, { x := 2, tl := .internal }], ret := .internal,
    body := .let 3 (.internal) false (.prim `Array.push [0, 1, 0]) <| .let 4 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [2, 0]) <| .ret 3 }

def C : Decl :=
  { name := `C, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .usize }, { x := 2, tl := .usize }, { x := 3, tl := .internal }], ret := .internal,
    body := .let 4 (.u8) false (.prim `USize.decLt [1, 2]) <| .cases 4 [
      (0, .ret 3),
      (1, .let 24 (.internal) false (.prim `Array.uget [0, 0, 1]) <| .let 20 (.usize) false (.lit (.int .usize 1)) <|
            .let 21 (.usize) false (.prim `USize.add [1, 20]) <| .let 23 (.internal) false (.proj (.obj 1) 3) <|
            .let 22 (.internal) false (.call `C [0, 21, 2, 23]) (.ret 22))] none }

def g : Decl :=
  { name := `g, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 0]) <|
      .let 3 (.internal) false (.prim `Array.mkEmpty [0, 0]) <| .let 4 (.internal) false (.call `P [0, 3, 2]) <|
      .let 5 (.usize) false (.lit (.int .usize 0)) <| .let 6 (.usize) false (.prim `Array.usize [0, 4]) <|
      .let 7 (.internal) false (.call `C [4, 5, 6, 2]) (.ret 7) }

def ext (n : Lean.Name) : ExtFn := { name := n, kind := .standard n.toString, params := [], ret := .obj }

def exts : List ExtFn :=
  [ext `Array.push, ext `Array.uget, ext `Array.usize, ext `Array.mkEmpty, ext `USize.decLt, ext `USize.add]

def src : Program := { decls := [P, C, g], exts }
def tgt : Program × Array Fuse.Event × Array Lean.Name := Fuse.program true src exts (total := fun _ => true)

#guard tgt.2.1.any fun
  | .site s => s.caller == `g && s.x == 7 && s.producer == `P && s.consumer == some `C && (s.outcome matches .fused ..)
  | _ => false

open Interp in
def prims : List (Lean.Name × Prim) :=
  [(`Array.mkEmpty, fun _ _ => alloc (.arr #[])),
   (`Array.push, fun _ args => do
      let [_, a, v] := args | bug "push"
      alloc (.arr ((← elems a).push v))),
   (`Array.usize, fun _ args => do
      let [_, a] := args | bug "usize"
      return .int (← elems a).size.toUInt64),
   (`Array.uget, fun _ args => do
      let [_, a, .int i] := args | bug "uget"
      let some x := (← elems a)[i.toNat]? | bug "uget: out of bounds"
      return x),
   (`USize.decLt, fun _ args => do
      let [.int a, .int b] := args | bug "decLt"
      return .int (if a < b then 1 else 0)),
   (`USize.add, fun _ args => do
      let [.int a, .int b] := args | bug "add"
      return .int (a + b))]

def runG (p : Program) : Except Interp.Err Interp.OV :=
  (Interp.run { decls := declMap p.decls, exts := extMap p.exts,
                prims := prims.foldl (fun m (n, q) => m.insert n q) {} } `g [.box 7]).result

#guard match runG src, runG tgt.1 with
  | .ok (.ctor 1 [.box 7, .struct []] []), .ok (.struct []) => true
  | _, _ => false
