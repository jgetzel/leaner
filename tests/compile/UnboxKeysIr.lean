import Leaner.Annot.Expect
import Hpl.Pass.Fields
import Hpl.Front.Rep
import Hpl.Pass.Unbox.Code
import Hpl.Pass.Unbox.Const
import Hpl.Pass.Unbox.Facts
import Hpl.Pass.Unbox.Loop
import Hpl.Pass.Realize

open Hpl

@[expect elab]
def signedKey : Ty.Lean := .const ``Int8

def arrayKey : Ty.Lean := .app ``Array [] [signedKey]

def keyCx : Unbox.Ctx := { decl := `run, sigs := {}, workers := {}, exts := {}, ret := .obj, word := 64 }

def callSt : Unbox.St :=
  { next := 3, tys := {(0, .obj), (1, .obj)}, keys := {(0, .anyTy), (1, .usizeTy), (2, .anyTy)} }

def planOf (keys : Std.HashMap Var Ty.Lean) (key : Ty.Lean) : Expr → Option Conversion
  | .conv c y => c.plan (keys.getD y.var .anyTy) key
  | _ => catchall% none

#guard match Unbox.letE 2 .anyTy .obj (.op (.drop .get) [0, 1]) keyCx callSt with
  | .ok (some (.obj, .op (.drop .get) xs), st) =>
    xs == [0, 3] && st.pre.toList.map (fun (_, t, e) => planOf st.keys t.key e) == [some (Conversion.coerce .usizeTy .obj .usize (.arg `_hpl_drop_get 1) none)]
  | _ => false

def scalarExt : ExtFn := { name := `scalar, kind := .standard "scalar", params := [], ret := .obj }

#guard match Unbox.primLean 2 .u64 `aliasFn [] scalarExt keyCx callSt with
  | .error (.cannot `run why true) => why == s!"`aliasFn`, a {Ty.obj.show}, bound as a {Ty.u64.show}"
  | _ => false
#guard (Unbox.primLean 2 .u64 `aliasFn [] { scalarExt with int := true } keyCx callSt).isOk
#guard (Unbox.primLean 2 .u64 `_hpl_alias [] scalarExt keyCx callSt).isOk
#guard (Unbox.cloLean 2 .obj (.get 0) [0] keyCx callSt).isOk
#guard match Unbox.cloLean 2 .u64 (.get 0) [0] keyCx callSt with
  | .error (.cannot `run why true) => why == s!"`{(CloOp.get 0).sig.name}`, a {Ty.obj.show}, bound as a {Ty.u64.show}"
  | _ => false

def keySt : Unbox.St :=
  { next := 3, tys := {(0, .obj), (1, .obj), (2, .obj)}
    keys := {(0, .natTy), (1, arrayKey), (2, .u8Ty)}, defs := {(0, .lit (.nat 0))} }

#guard Place.TL.erased.key != Place.TL.internal.key
#guard Ty.Lean.specialize? [.var 0, .arrow (.var 0) (.var 1)] (.listOf (.var 1))
  [none, some (.arrow signedKey .natTy)] (some (.listOf .natTy)) == some ([signedKey, .arrow signedKey .natTy], .listOf .natTy)
#guard (Ty.Lean.specialize? [.var 0] (.var 0) [some signedKey] (some .u8Ty)).isNone

#guard match Unbox.argumentKeys "join" [1, 2] [.var 0, .var 0] .erasedTy none keyCx keySt with
  | .error (.check _) => true
  | _ => false

#guard match Unbox.asTy 0 .obj .ret none keyCx { callSt with keys := callSt.keys.erase 0 } with
  | .error (.check _) => true
  | _ => false

#guard match Unbox.asTy 0 .u8 .ret none keyCx { keySt with keys := {} } with
  | .error (.check _) => true
  | _ => false

#guard match Unbox.arrayArg 1 .replicate [2, 0] 1 0 .u8 keyCx keySt with
  | .ok (_, st) => st.pre.toList.map (·.2.1.key) == [signedKey]
  | _ => false

#guard match Unbox.arrayArg 1 .replicate [2, 0] 1 0 .u8 keyCx { keySt with keys := keySt.keys.erase 1 } with
  | .error (.check _) => true
  | _ => false

def signedPair : Ty.Lean := .app `Pair [] [signedKey, .u8Ty]
def pairTemplates : Ty.Datas := Ty.Data.index [⟨`Pair, 2, [[(.obj 1, .var 1), (.obj 0, .var 0)]]⟩]

#guard (Fields.slotKey pairTemplates .obj signedPair (.obj 0) ([] : Fields.Reads)).toOption == some signedKey
#guard (Fields.slotKey {} .obj signedPair (.obj 0) ([(.obj 0, 1, .stated signedKey .u8)] : Fields.Reads)).toOption == some signedKey
#guard (Fields.slotKey {} .obj signedPair (.obj 0) ([(.obj 0, 1, .stated signedKey .u8), (.obj 0, 2, .u8)] : Fields.Reads)).toOption.isNone
#guard (Fields.slotKey {} .obj signedPair (.obj 0) ([] : Fields.Reads)).toOption.isNone

def genericConversion : Expr := (Expr.unbox .u8 0).withPlan (some (Conversion.coerce (.var 0) .obj .u8 .ret none))

#guard ((Place.TL.stated (.var 0) .u8).instKeys [signedKey]).key == signedKey
def genericCode : Code := .let 0 (.stated (.var 0) .obj) false (.lit .erased) (.let 1 (.stated (.var 0) .u8) false genericConversion (.ret 1))
#guard match Code.instKeys [signedKey] genericCode with
  | c@(.let _ _ _ _ (.let 1 t _ e _)) => planOf (c.keyMap []) t.key e == some (Conversion.coerce signedKey .obj .u8 .ret none)
  | _ => false

def typedConst : Program :=
  let ret := Place.TL.stated arrayKey (.arr .u8)
  Unbox.constConversions {
    exts := [{ name := `bytes, kind := .const "bytes" true, params := [], ret := .obj }]
    decls := [{ name := `readBytes, formals := [], ret,
                body := .let 0 (.stated (.const ``ByteArray) .obj) false (.prim `bytes []) <|
                  .let 1 ret false (.unbox (.arr .u8) 0) (.ret 1) }] }

#guard match typedConst.decls with
  | [reader, accessor] => accessor.once && accessor.ret.key == arrayKey &&
    accessor.keyMap[0]? == some (.const ``ByteArray) && accessor.keyMap[1]? == some arrayKey &&
    reader.body.callsTo accessor.name
  | _ => false
#guard match Unbox.loopPre `loop [(0, .arr .u8)] keySt.keys [1] 3 with
  | [(3, tl, e)] => tl.key == arrayKey && planOf keySt.keys tl.key e == some (Conversion.coerce arrayKey .obj (.arr .u8) (.arg `loop 1) none)
  | _ => false

def captureCx : Unbox.Ctx :=
  { keyCx with keys := fun _ => some (([signedKey, .u8Ty], .natTy), [0]) }

#guard match Unbox.callKeys 2 `closure [0, 1] (some 3) captureCx keySt with
  | .ok (ks, _) => ks == [.erasedTy, signedKey]
  | _ => false
#guard match Unbox.callKeys 2 `closure [0, 1] none captureCx keySt with
  | .ok (ks, _) => ks == [signedKey, .u8Ty]
  | _ => false

namespace KeyEvidence

def arr (k : Ty.Lean) : Ty.Lean := .app ``Array [] [k]
def opt (k : Ty.Lean) : Ty.Lean := .app ``Option [] [k]
def pair (a b : Ty.Lean) : Ty.Lean := .app ``Prod [] [a, b]
def stringKey := Ty.Lean.const ``String
def sample := Ty.Lean.const `Sample

#guard Ty.Lean.substitution? [.listOf (.var 0)] (opt (.var 0))
  [some (.listOf stringKey)] (some (opt .anyTy)) true == some [stringKey]
#guard Ty.Lean.substitution? [arr (.var 0)] (.var 0)
  [some (arr .anyTy)] (some sample) true == some [sample]
#guard Ty.Lean.substitution? [arr (.var 0)] (.var 0)
  [some (arr .erasedTy)] (some sample) true == some [sample]
#guard Ty.Lean.substitution? [.var 0, .var 0] .natTy
  [some (pair .anyTy .natTy), some (pair stringKey .anyTy)] none true == some [pair stringKey .natTy]
#guard Ty.Lean.substitution? [.var 0, .var 0] .natTy
  [some (.arrow .anyTy sample), some (.arrow .natTy .erasedTy)] none true == some [.arrow .natTy sample]
#guard Ty.Lean.substitution? [.var 0] (.var 0)
  [some (arr (.arrow .anyTy .u8Ty))] (some (arr (.arrow .natTy .anyTy))) true == some [arr (.arrow .natTy .u8Ty)]
#guard (Ty.Lean.substitution? [.var 0] (.var 0)
  [some (pair .anyTy .u8Ty)] (some (pair .natTy .u32Ty)) true).isNone
#guard (Ty.Lean.substitution? [arr (.var 0)] (.var 0)
  [some (arr (.const ``ByteArray))] (some stringKey) true).isNone
#guard (Ty.Lean.specialize? [arr (.var 0)] (.var 0)
  [some (arr .anyTy)] (some sample)).isNone

#guard match Unbox.argumentKeys "read" [1] [arr (.var 0)] (.var 0) (some sample)
    keyCx { keySt with keys := {(1, arr .anyTy)} } with
  | .ok (ks, _) => ks == [arr sample]
  | _ => false

def listed (us : List Nat) (k : Ty.Lean) : Ty.Lean := .app ``List us [k]

#guard match Unbox.argumentKeys "toArray" [1] [.listOf (.var 0)] (arr (.var 0)) (some (arr sample))
    keyCx { keySt with keys := {(1, listed [0] sample)} } with
  | .ok (ks, _) => ks == [.listOf sample]
  | _ => false
#guard (Ty.Lean.specialize? [.listOf (.var 0)] (arr (.var 0)) [some (listed [0] sample)] (some (arr sample))).isNone
#guard Ty.Lean.substitution? [listed [1] (.var 0)] (arr (.var 0))
  [some (.listOf sample)] (some (arr sample)) true == some [sample]
#guard Ty.Lean.substitution? [.var 0] (.var 0)
  [some (listed [1] (arr .anyTy))] (some (.listOf (.app ``Array [0] [sample]))) true ==
    some [listed [1] (.app ``Array [0] [sample])]
#guard (Ty.Lean.substitution? [listed [0] (.var 0)] (arr (.var 0))
  [some (listed [1] sample)] (some (arr sample)) true).isNone
#guard (Ty.Lean.substitution? [.var 0, .var 0] (.var 0)
  [some (.listOf sample), some (listed [1] sample)] (some (listed [0] sample)) true).isNone
#guard (Ty.Lean.substitution? [.listOf (.var 0)] (arr (.var 0))
  [some (listed [0] stringKey)] (some (arr sample)) true).isNone
#guard (Ty.Lean.substitution? [.listOf (.var 0)] (arr (.var 0))
  [some (.app ``List [0] [sample, sample])] (some (arr sample)) true).isNone

end KeyEvidence

namespace ArrayEvidence

def objArg (erased : Bool) : ExtParam := { ty := .obj, borrow := false, erased }

def copyFn : ExtFn :=
  { name := `Leaner.copy._redArg, kind := .lean "copy", params := [objArg false], ret := .obj }

def setFn : ExtFn :=
  { name := `Array.set, kind := .standard "set", ret := .obj,
    params := [objArg true, objArg false, objArg false, objArg false, objArg true] }

def copyAndSet : Code :=
  .let 3 (.stated .anyTy .obj) false (.prim copyFn.name [1]) <|
  .let 4 (.stated .anyTy .obj) false (.prim setFn.name [0, 3, 2, 0, 0]) (.ret 4)

def runCopy : Except Unbox.Error (Code × Unbox.St) :=
  Unbox.code copyAndSet { keyCx with exts := extMap [copyFn, setFn], ret := .arr .u8 }
    { next := 5, tys := {(0, .obj), (1, .arr .u8), (2, .obj)}, keys := {(0, .erasedTy), (1, arrayKey), (2, .natTy), (3, .anyTy), (4, .anyTy)},
      defs := {(0, .lit .erased)} }

#guard match runCopy with
  | .ok (c, s) =>
    c.binders.map (·.2.key) == [arrayKey, signedKey, arrayKey] &&
    s.keys[3]? == some arrayKey && s.keys[4]? == some arrayKey && s.keys[5]? == some signedKey
  | _ => false

#guard Unbox.arrayResultKey? { keySt with ren := {(3, 1)}, keys := keySt.keys.insert 3 .anyTy } .get [3, 0] == some signedKey
#guard Unbox.arrayResultKey? keySt .replicate [2, 0] == none

end ArrayEvidence

namespace ProjectionEvidence

def outerKey : Ty.Lean := .app `Pair [] [signedPair, .natTy]

def pairTy (t : Ty) : Ty :=
  .struct (.lean signedPair) (Layout.structRec 0 [(.obj 1, .u8), (.obj 0, t)])

def outerTy : Ty :=
  .struct (.lean outerKey) (Layout.structRec 0 [(.obj 1, .obj), (.obj 0, pairTy .obj)])

def project (datas : Ty.Datas) : Except Unbox.Error (Code × Unbox.St) := do
  let ctx := { keyCx with datas, ret := pairTy .u8, result := signedPair }
  let (c, s) ← Unbox.code (.let 1 (.stated .anyTy .obj) false (.proj (.obj 0) 0) (.ret 1)) ctx
    { next := 2, tys := {(0, outerTy)}, keys := {(0, outerKey), (1, .anyTy)} }
  Realize.run { dce := false } ctx [(0, .stated outerKey outerTy)] s.next c

def projectShow (datas : Ty.Datas) : String :=
  match project datas with
  | .ok (c, s) => toString (repr ((Code.binders c).map fun (b : Var × Place.TL) => b.2.key)) ++ toString (repr s.keys[1]?)
  | .error e => s!"err {e.text}"

#guard match project pairTemplates with
  | .ok (c, s) =>
    c.binders.map (·.2.key) == [signedPair, .u8Ty, signedKey, signedKey, signedPair] && s.keys[1]? == some signedPair
  | _ => false

#guard match project {} with
  | .error (.check _) => true
  | _ => false

end ProjectionEvidence

namespace KeyEvidence

def trailingCtx (erased : Bool) : Unbox.Ctx :=
  let p : ExtParam := { ty := .obj, borrow := true, erased := false }
  let e : ExtFn :=
    { name := `trailing, kind := .lean "trailing", ret := .obj,
      params := [p, { p with erased }], keys := some ([arr (.var 0), .erasedTy], .var 0) }
  { keyCx with exts := {(`trailing, e)} }

def resultSt (result : Ty.Lean) : Unbox.St :=
  { keySt with keys := keySt.keys.insert 2 result }

#guard match Unbox.callKeys 2 `trailing [1] none (trailingCtx true) (resultSt signedKey) with
  | .ok (ks, _) => ks == [arrayKey]
  | _ => false
#guard match Unbox.callKeys 2 `trailing [1] none (trailingCtx false) (resultSt signedKey) with
  | .error (.check _) => true
  | _ => false
#guard match Unbox.callKeys 2 `trailing [1] none (trailingCtx true) (resultSt .u8Ty) with
  | .error (.check _) => true
  | _ => false
#guard match Unbox.callKeys 2 `trailing [1] (some 2) (trailingCtx true) (resultSt (.arrow .erasedTy signedKey)) with
  | .ok (ks, _) => ks == [arrayKey]
  | _ => false

end KeyEvidence

namespace FieldStorage

def dataKey : Ty.Lean := .app `Store [] [signedKey, arrayKey]
def data := Ty.Data.index [⟨`Store, 2, [[(.obj 0, .var 0), (.obj 1, .var 1)]]⟩]
def layouts : List (Slot × Ty) := [(.obj 1, .arr .u8), (.obj 0, .u8)]
def record : Ty := .struct (.tuple (.lean dataKey)) (Layout.structRec 0 layouts)
def cell : AdtInfo := { name := .cell (.lean dataKey), ctors := [Layout.hplRec 0 layouts], deep := true }
def sum : AdtInfo := { name := .lean dataKey, ctors := [Layout.leanRec 0 layouts], byValue := true, deep := true }

#guard record.fieldOwner (.app `Store [] [.var 0, .anyTy]) == dataKey
#guard record.fieldOwner (.app `Store [] [.var 0, .var 0]) == .app `Store [] [.var 0, .var 0]
#guard record.fieldOwner (.app `Store [] [.u8Ty, .anyTy]) == .app `Store [] [.u8Ty, .anyTy]
#guard (Ty.adt cell.name).fieldOwner .anyTy == dataKey
#guard (Ty.sum sum.name).fieldOwner .anyTy == dataKey

def roundTrip (lay : Ty) (mk read : Expr) : Bool := Id.run do
  let cx := { keyCx with datas := data, adts := adtMap [cell, sum], ret := .arr .u8 }
  let st : Unbox.St :=
    { next := 4, tys := {(0, .obj), (1, .arr .u8)}, keys := {(0, .anyTy), (1, arrayKey), (2, .anyTy), (3, .anyTy)},
      hints := {(2, lay)} }
  let body := Code.let 2 (.stated .anyTy .obj) false (.ctor 0 2 0 0 [(.obj 0, 0), (.obj 1, 1)]) <|
    .let 3 (.stated .anyTy .obj) false (.proj (.obj 1) 2) (.ret 3)
  let .ok (.let 4 f _ (.conv uc _) (.let 2 o _ e (.let 3 a _ u (.ret _))), s) := Unbox.code body cx st | return false
  unless uc.kind f.key == .unbox && uc.held == .u8 do return false
  return f.key == signedKey && uc.edge == some (.field 0 (.obj 0)) && o.lay == lay && e == mk && u == read &&
    a.key == arrayKey && a.lay == .arr .u8 && s.keys[3]? == some arrayKey

#guard roundTrip record (.mk [1, 4]) (.field 0 2)
#guard roundTrip (.adt cell.name) (.ctor 0 1 0 1 [(.obj 0, 1), (.scalar 1 0 .u8, 4)]) (.proj (.obj 0) 2)
#guard roundTrip (.sum sum.name) (.vmk 0 [1, 4]) (.vfield 0 0 2)

#guard match Unbox.ctorStorage (.sum sum.name) 0 (some 0)
    { keyCx with adts := adtMap [{ sum with ctors := [Layout.leanRec 1 layouts, Layout.leanRec 0 layouts] }] } keySt with
  | .error (.cannot _ _ true) => true
  | _ => false

def casesData := Ty.Data.index [⟨`Choice, 0, [[(.obj 0, signedKey)], [(.obj 0, .u8Ty)]]⟩]
def readCase (v : Var) : Code := .let v (.stated .anyTy .obj) false (.proj (.obj 0) 0) (.ret (.of v))

#guard match Unbox.code (.cases 0 [(0, .jp 7 [] {} (.cases 0 [(1, readCase 1)] none) (readCase 2)), (1, readCase 3)] (readCase 4))
    { keyCx with datas := casesData }
    { next := 5, tys := {(0, .obj)}, keys := {(0, .const `Choice), (1, .anyTy), (2, .anyTy), (3, .anyTy), (4, .anyTy)} } with
  | .ok (_, s) => s.keys[1]? == some .u8Ty && s.keys[2]? == some signedKey && s.keys[3]? == some .u8Ty &&
                  s.keys[4]? == some .anyTy && s.ctorOf.isEmpty
  | _ => false

end FieldStorage

namespace CoercionEvidence

def coerced (src dst : Ty) (edge : Conversion.Edge) (y : Operand) : Expr :=
  .conv (.ofPlan (Conversion.coerce .anyTy src dst edge none)) y

def roundTrip : Code :=
  .let 1 (.stated .anyTy .obj) false (.proj (.obj 0) 0) <|
  .let 2 (.stated .anyTy .obj) false (.var 1) <|
  .let 3 (.stated .anyTy .u8) false (coerced .obj .u8 .scrut 2) <|
  .let 4 (.stated .anyTy .obj) false (coerced .u8 .obj (.arg `consumer 0) 3) (.ret 4)

def lets (c : Code) : List (Var × Expr) := c.collect fun
  | .let x _ _ e _ => [(x, e)]
  | _ => catchall% []

#guard match Unbox.code roundTrip { keyCx with datas := pairTemplates }
    { next := 5, tys := {(0, .obj)}, keys := {(0, signedPair), (1, .anyTy), (2, .anyTy), (3, .anyTy), (4, .anyTy)} } with
  | .ok (code, st) => match code.binders with
    | [(1, f), (3, u), (4, b)] =>
      [f.key, u.key, b.key].all (· == signedKey) && st.keys[3]? == some signedKey && st.keys[4]? == some signedKey &&
      ((lets code).lookup 3).bind (planOf st.keys u.key) == some (Conversion.coerce signedKey .obj .u8 .scrut none) &&
      ((lets code).lookup 4).bind (planOf st.keys b.key) == some (Conversion.coerce signedKey .u8 .obj (.arg `consumer 0) none)
    | _ => false
  | _ => false

#guard (Unbox.refineCoercion? keySt (.stated .anyTy .u8) (coerced .u8 .obj .ret 2)).isNone
#guard (Unbox.refineCoercion? keySt (.stated .anyTy .u8) (.unbox .u8 2)).isNone
#guard (Unbox.refineCoercion? keySt (.stated signedKey .u8) (.conv (.ofPlan (Conversion.coerce signedKey .obj .u8 .ret none)) 2)).isNone
#guard (Unbox.refineCoercion? keySt (.stated .anyTy .u8) (coerced .obj .u8 .ret 2)).map (·.1.key) == some .u8Ty

def recordArray (planar : Bool) : Ty :=
  let r := Layout.structRec 0 [(.scalar 0 0 .u8, .u8), (.scalar 0 1 .u8, .u8)]
  .arr (.struct (.lean signedPair) (if planar then Layout.planar r else r))

def sourceSt : Unbox.St := { keySt with keys := {(1, .app ``Array [] [signedPair])} }

#guard recordArray true == recordArray false
#guard (Unbox.refineCoercion? sourceSt (.stated .anyTy .obj) (coerced (recordArray true) .obj .ret 1)).isSome
#guard (Unbox.refineCoercion? sourceSt (.stated .anyTy (recordArray false)) (coerced .obj (recordArray true) .scrut 1)).isNone

def aliasPlan (source declared : Ty.Lean) (ct : Bool) : Option (Code × Unbox.St) :=
  let c := Conversion.coerce declared .obj .u8 (.arg `receiver 1) none
  let t := Place.TL.stated declared .obj
  let b := Code.let 1 t ct (.var 0) <|
    .let 2 t false (.var 1) <|
    .let 3 (Place.TL.stated declared .u8) false (.conv (.ofPlan c) 2) (.ret 3)
  (Unbox.code b { keyCx with ret := .u8 }
    { next := 4, tys := {(0, .obj)}, keys := {(0, source), (1, declared), (2, declared), (3, declared)} }).toOption

def followed (source declared : Ty.Lean) (ct : Bool) : Bool := Id.run do
  let some (body, st) := aliasPlan source declared ct | return false
  let .let 3 t false (.conv uc a) (.ret _) := body | return false
  unless uc.kind t.key == .unbox && uc.held == .u8 do return false
  let d : Decl := { name := `followed, formals := [{ x := 0, tl := .stated source .obj }], ret := t, body }
  let [event] := Rep.events (.of { decls := [d] }) d | return false
  return a.var == 0 && a.cast.isSome == ct && !event.stale && event.src == some 0 &&
    some event.plan == uc.plan source t.key && st.keys[3]? == some declared &&
    t.key == declared && uc.plan source t.key == some { Conversion.coerce declared .obj .u8 (.arg `receiver 1) none with src.key := source }

#guard followed .anyTy signedKey false
#guard followed .anyTy signedKey true
#guard followed signedKey .anyTy true

#guard [Ty.Lean.u8Ty, Ty.Lean.erasedTy].all fun source =>
  match aliasPlan source signedKey false with
  | some (body, _) =>
    let d : Decl := { name := `conflict, formals := [{ x := 0, tl := .stated source .obj }], ret := .stated signedKey .u8, body }
    match Rep.events (.of { decls := [d] }) d with
    | [event] => !event.stale && event.plan.src.key == source && event.plan.dst.key == signedKey
    | _ => false
  | none => false

def aliasSt : Unbox.St :=
  { next := 3, tys := {(0, .u8)}, keys := {(0, .anyTy), (1, signedKey)}, ren := {(1, .of 0)} }
def boxPlan : Place.TL := .stated signedKey .obj
def boxed : Expr := .conv (.ofPlan (Conversion.coerce signedKey .u8 .obj .ret none)) 1

#guard (Unbox.refineCoercion? aliasSt boxPlan boxed).isNone
#guard planOf aliasSt.keys boxPlan.key (boxed.mapOps fun y => aliasSt.ren.getD y.var y) ==
  some { Conversion.coerce signedKey .u8 .obj .ret none with src.key := .anyTy }
#guard (Unbox.refineCoercion? { aliasSt with tys := {(0, .u8), (1, .u8)} } boxPlan boxed).isNone
#guard (Unbox.refineCoercion? { aliasSt with tys := {(0, .u32)} } boxPlan boxed).isNone
#guard (Unbox.refineCoercion? { aliasSt with keys := {(0, .anyTy), (1, .u8Ty)} } boxPlan boxed).isNone

end CoercionEvidence

#guard Ty.Lean.anyTy.refineRead (none : Option Ty.Lean) == .anyTy
#guard Ty.Lean.anyTy.refineRead (some Ty.Lean.erasedTy) == .anyTy
#guard Ty.Lean.u8Ty.refineRead (some signedKey) == .u8Ty
#guard (KeyEvidence.arr .anyTy).refineRead (some arrayKey) == arrayKey
#guard (KeyEvidence.arr .anyTy).refineRead (some signedPair) == KeyEvidence.arr .anyTy
