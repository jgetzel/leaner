import Leaner.Annot.Expect
import Hpl.Pass.Fuse.Emit
import Hpl.Pass.Fuse.Rep
import Hpl.Pass.Fuse.Program
open Hpl

@[expect elab]
def lbT : Ty := lbTy

def ext (n : Lean.Name) : ExtFn := { name := n, kind := .standard n.toString, params := [], ret := .obj }

def exts : List ExtFn :=
  [ext `Array.push, ext `Array.uget, ext `Array.usize, ext `Array.mkEmpty,
   ext `USize.decLt, ext `USize.add, ext `List.reverse._redArg]

def keptLb (log : Array Fuse.Event) (caller : Lean.Name) (r : Nat) : Bool :=
  let rs := log.filterMap fun
    | .site s => if s.caller == caller && s.x == r then some s.outcome else none
    | _ => none
  rs.contains (.kept .builder) && !rs.any (fun o => o matches .fused ..)

def P : Decl :=
  { name := `P, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }, { x := 2, tl := (.stated .lbFrameTy lbT) }], ret := .internal,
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

#guard keptLb (Fuse.program true { decls := [P, C, g], exts } exts (total := fun _ => true)).2.1 `g 7

def Q : Decl :=
  { name := `Q, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.internal) false (.prim `Array.push [0, 1, 0]) <| .ret 2 }

def D : Decl :=
  { name := `D, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .usize }, { x := 2, tl := .usize }, { x := 3, tl := (.stated .lbFrameTy lbT) }], ret := (.stated .lbFrameTy lbT),
    body := .let 4 (.u8) false (.prim `USize.decLt [1, 2]) <| .cases 4 [
      (0, .ret 3),
      (1, .let 24 (.internal) false (.prim `Array.uget [0, 0, 1]) <| .let 20 (.usize) false (.lit (.int .usize 1)) <|
            .let 21 (.usize) false (.prim `USize.add [1, 20]) <| .let 23 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [3, 24]) <|
            .let 22 ((.stated .lbFrameTy lbT)) false (.call `D [0, 21, 2, 23]) (.ret 22))] none }

def h : Decl :=
  { name := `h, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 0]) <|
      .let 3 (.internal) false (.prim `Array.mkEmpty [0, 0]) <| .let 4 (.internal) false (.call `Q [0, 3]) <|
      .let 5 (.usize) false (.lit (.int .usize 0)) <| .let 6 (.usize) false (.prim `Array.usize [0, 4]) <|
      .let 7 ((.stated .lbFrameTy lbT)) false (.call `D [4, 5, 6, 2]) <| .let 8 (.internal) false (.op (.lb .done) [7]) (.ret 8) }

#guard keptLb (Fuse.program true { decls := [Q, D, h], exts } exts (div := fun _ => false) (total := fun _ => true)).2.1 `h 7

def R : Decl :=
  { name := `R, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.internal) false (.ctor 1 2 0 0 [(.obj 0, 0), (.obj 1, 1)]) <| .let 3 (.internal) false (.prim `List.reverse._redArg [2]) <| .ret 3 }

def L : Decl :=
  { name := `L, formals := [{ x := 0, tl := .internal }, { x := 1, tl := (.stated .lbFrameTy lbT) }], ret := (.stated .lbFrameTy lbT),
    body := .cases 0 [
      (0, .ret 1),
      (1, .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.proj (.obj 1) 0) <| .let 4 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 2]) <|
            .let 5 ((.stated .lbFrameTy lbT)) false (.call `L [3, 4]) (.ret 5))] none }

def k : Decl :=
  { name := `k, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 ((.stated .lbFrameTy lbT)) false (.op (.lb .new) []) <| .let 2 ((.stated .lbFrameTy lbT)) false (.op (.lb .snoc) [1, 0]) <|
      .let 3 (.internal) false (.ctor 0 0 0 0 []) <| .let 4 (.internal) false (.call `R [0, 3]) <|
      .let 7 ((.stated .lbFrameTy lbT)) false (.call `L [4, 2]) <| .let 8 (.internal) false (.op (.lb .done) [7]) (.ret 8) }

#guard keptLb (Fuse.program true { decls := [R, L, k], exts } exts (div := fun _ => false) (total := fun _ => true)).2.1 `k 7
