module

public import Hpl.Sem.Interp

public section

namespace Hpl.Interp

class Ctx.Plain (cx : Ctx) : Prop where
  casts : cx.casts = none

instance Ctx.Plain.lit {decls : Std.HashMap Lean.Name Decl} {aux : Std.HashMap Lean.Name Decl} {exts : Std.HashMap Lean.Name ExtFn} {adts : Std.HashMap Ty.Key AdtInfo} {prims : Std.HashMap Lean.Name Prim} {raw : Std.HashMap Lean.Name RawPrim} {counted : Bool} {intWord : Bool} {plantInt : Bool} {plantSum : Bool} {facts : Bool} {lazyConsts : Bool} {heap0 : Array Cell} {consts0 : Std.HashMap Lean.Name Val} {whyNot : Std.HashMap Lean.Name String} :
    Ctx.Plain { decls, aux, exts, adts, prims, raw, counted, intWord, plantInt, plantSum, facts, lazyConsts, heap0, consts0, whyNot, casts := none } := ⟨rfl⟩

instance Ctx.Plain.upd (cx : Ctx) [h : cx.Plain] {decls : Std.HashMap Lean.Name Decl} {aux : Std.HashMap Lean.Name Decl} {exts : Std.HashMap Lean.Name ExtFn} {adts : Std.HashMap Ty.Key AdtInfo} {prims : Std.HashMap Lean.Name Prim} {raw : Std.HashMap Lean.Name RawPrim} {counted : Bool} {intWord : Bool} {plantInt : Bool} {plantSum : Bool} {facts : Bool} {lazyConsts : Bool} {heap0 : Array Cell} {consts0 : Std.HashMap Lean.Name Val} {whyNot : Std.HashMap Lean.Name String} :
    Ctx.Plain { decls, aux, exts, adts, prims, raw, counted, intWord, plantInt, plantSum, facts, lazyConsts, heap0, consts0, whyNot, casts := cx.casts } := ⟨h.casts⟩

instance initCx.plain (cx : Ctx) : (initCx cx).Plain := ⟨initCx_casts cx⟩

end Hpl.Interp
