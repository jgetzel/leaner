import Leaner.Annot.Expect
import Hpl.Pass.Layout

open Hpl

def flt : Place.TL := .stated .anyTy .f64

def fill (v : Place.TL) : Decl :=
  { name := `f, formals := [{ x := 0, tl := .nat }, { x := 1, tl := v }], ret := .internal, body := .let 2 .internal false (.op (.fuse .faFill) [0, 1]) (.ret 2) }

@[expect elab] def fillScalar : Decl := fill flt

def fillBoxed : Decl := fill .internal

def ofArray (a : Place.TL) : Decl :=
  { name := `g, formals := [{ x := 0, tl := a }], ret := .internal, body := .let 1 .internal false (.op (.fuse .strOfArr) [0]) (.ret 1) }

def stackLow : Decl :=
  { name := `h, formals := [], ret := .bool, body := .let 0 .bool false (.op (.fuse .stackLow) []) (.ret 0) }

#guard (Layout.program { decls := [fillScalar] }).isEmpty
#guard !(Layout.program { decls := [fillBoxed] }).isEmpty
#guard (Layout.program { decls := [ofArray .internal] }).isEmpty
#guard !(Layout.program { decls := [ofArray .u64] }).isEmpty
#guard (Layout.program { decls := [stackLow] }).isEmpty
