module

public meta import Leaner.Annot.Ext

public meta section

open Lean

meta initialize unlikelyAttr.registerAttr `unlikely "the identity on a scalar that is rarely true: hpl emits a test of a call as __builtin_expect(b, 0) (hpl)"
