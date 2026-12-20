import Leaner.Annot.Expect
import Hpl.Pass.Layout

open Hpl

@[expect elab] def kept : Decl := { name := `f, formals := [{ x := 0, tl := .u64 }], ret := .u64, body := .ret 0 }

def returnedAs : Decl := { name := `f, formals := [{ x := 0, tl := .u64 }], ret := .u32, body := .ret 0 }

def boundAs : Decl := { name := `f, formals := [{ x := 0, tl := .u64 }], ret := .u32, body := .let 1 .u32 false (.var 0) (.ret 1) }

def static (t : Place.TL) : Decl :=
  { name := `g, formals := [], ret := .internal, body := .let 0 t false (.lit (.static (.ctor 1 [.scalar 0]))) (.ret 0) }

#guard (Layout.program { decls := [kept] }).isEmpty
#guard !(Layout.program { decls := [returnedAs] }).isEmpty
#guard !(Layout.program { decls := [boundAs] }).isEmpty
#guard (Layout.program { decls := [static .internal] }).isEmpty
#guard !(Layout.program { decls := [static .u64] }).isEmpty
