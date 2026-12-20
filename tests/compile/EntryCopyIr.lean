import Leaner.Annot.Expect
import Hpl.Back.EmitC.Program
import Hpl.Pass.Fold
open Hpl

@[expect elab] def listData : Place.LData :=
  { name := "List", params := [0], ctors := [[], [{ ty := .var 0 [], lean := .obj 0 }, { ty := .data "List" [.var 0 []], lean := .obj 1 }]] }

def withParam (t : Place.TL) (acomps : Option (List Bool)) : Program :=
  { ldata := [listData]
    decls := [{ name := `f, formals := [{ x := 0, tl := t, assumed := true, acomps }], ret := .internal, body := .ret (.of 0) }] }

def fnTy : Place.LTy := .fn [.scalar] .scalar

#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := fnTy, lay := .obj } none) []) matches .error _
#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := .var 0 [], lay := .obj } none) []) matches .error _
#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := .any, lay := .obj } none) []) matches .error _
#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := .data "List" [fnTy], lay := .obj } (some [true, false])) []) matches .error _
#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := .data "List" [.any], lay := .obj } (some [false, true])) []) matches .ok _
#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := .data "List" [.leaf], lay := .obj } (some [true, true])) []) matches .ok _
#guard (EmitC.entryCopyCheck (withParam { key := .anyTy, ty := .leaf, lay := .obj } none) []) matches .ok _

def foldDecl : Decl :=
  { name := `g, formals := [{ x := 0, assumed := true, tl := { key := .anyTy, ty := .data "List" [.leaf], lay := .obj } }, { x := 1, tl := { key := .anyTy, ty := .data "List" [.leaf], lay := .obj } }], ret := .internal,
    body := .ret (.of 0) }

#guard ((Fold.eraseUnclaimed foldDecl).params.map (·.2.ty)).map (reprStr ·) == [reprStr (Place.LTy.data "List" [.leaf]), reprStr Place.LTy.any]
