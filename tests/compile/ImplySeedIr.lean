import Hpl.Pass.Imply
import Hpl.Pass.RcCheck
open Hpl

def g (bound : Option Nat) : Decl :=
  { name := `g, formals := [{ x := 0, tl := .internal, bound }], ret := .internal,
    body := .let 1 (.internal) false (.prim `Nat.add [0, 0]) <| .let 2 (.internal) false (.prim `Nat.sub [1, 0]) <| .dec 0 <| .dec 1 <| .ret 2 }

def nat2 (n : Lean.Name) (c : String) : ExtFn :=
  { name := n, kind := .standard c, params := [{ ty := .obj, borrow := true, erased := false }, { ty := .obj, borrow := true, erased := false }],
    ret := .obj }

def ok (d : Decl) : Bool :=
  match RcCheck.check (RcCheck.cxOf { decls := [d], exts := [nat2 `Nat.add "lean_nat_add", nat2 `Nat.sub "lean_nat_sub"] }) d with
  | .ok () => true
  | .error _ => false

def hasDec (d : Decl) : Bool := (toString (repr d.body)).contains "dec"

#guard !hasDec (Imply.decl 64 (g (some 100)))
#guard ok (g (some 100)) && ok (Imply.decl 64 (g (some 100)))
#guard hasDec (Imply.decl 64 (g none)) && ok (Imply.decl 64 (g none))
#guard hasDec (Imply.decl 64 (g (some (2 ^ 63)))) && ok (Imply.decl 64 (g (some (2 ^ 63))))
