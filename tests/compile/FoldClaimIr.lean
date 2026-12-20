import Leaner.Annot.Expect
import Hpl.Pass.Fold
open Hpl

@[expect elab] def listLeaf : Place.TL := { key := .listOf .natTy, ty := .data "List" [.leaf], lay := .obj }

def base : Decl :=
  { name := `g, formals := [{ x := 0, tl := listLeaf, assumed := true, acomps := some [true, true], mode := some { unique := true, comps := [true, true] } }], ret := .internal, body := .ret (.of 0), made := [(`g, .hpl)] }

def named (n : Lean.Name) (d : Decl) : Decl := { d with name := n }

#guard Fold.sameKey base base
#guard !Fold.sameKey base { base with formals := base.formals.map ({ · with assumed := false }) }
#guard !Fold.sameKey base { base with formals := base.formals.map ({ · with acomps := some [true, false] }) }
#guard !Fold.sameKey base { base with formals := base.formals.map ({ · with mode := none }) }
#guard !Fold.sameKey base { base with formals := base.formals.map ({ · with tl := { listLeaf with ty := .data "List" [.any] } }) }

def mergedNames (ds : List Decl) : List Lean.Name :=
  ((Fold.merge ((default : Program).withDecls ds) fun _ => false).1.decls.map (·.name))

def pair (a b : Decl) : List Decl := [named `f1 a, named `f2 b]

#guard (mergedNames (pair base base)).length == 1
#guard (mergedNames (pair base { base with formals := base.formals.map ({ · with acomps := some [true, false] }) })).length == 2
#guard (mergedNames (pair base { base with formals := base.formals.map ({ · with assumed := false, acomps := none, mode := none }) })).length == 2
