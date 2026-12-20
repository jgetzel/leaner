module

public import Hpl.Driver.Typed.Base
public import Hpl.Front.Typed.Input
import Leaner.Annot.Ext
import Hpl.Driver.Typed.CaseParams
import Hpl.Driver.Typed.SlotCasts
import Hpl.Front.Import.Lty
import Hpl.Front.Layout.Heads
import Hpl.Front.Prim
import Hpl.Front.Typed.Primitive
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.NameMangling
import Lean.Compiler.LCNF.BaseTypes
import all Lean.Compiler.LCNF.ToImpure
import Lean.Util.FoldConsts
import Lean.OriginalConstKind
import Hpl.Front.CSym

open Leaner

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

private def typeRefs (t : Lean.Expr) (acc : List Name) : List Name :=
  t.foldConsts acc fun n ns => n :: ns

private def opaqueType (env : Environment) (t : Lean.Expr) : MetaM Bool := do
  let base := match t.consumeMData with
    | .proj _ _ value => value.getAppFn
    | other => other
  let .const n _ := base | return false
  return getOriginalConstKind? env n == some .opaque && (← Meta.isType t)

private def opaqueSlots (env : Environment) (name : Name) (type : Lean.Expr) (arity : Nat) :
    CoreM (Array OpaqueSlot) := do
  unless (type.find? (·.isAny)).isSome do return #[]
  let some info := env.find? name | return #[]
  let params := getParamTypes type
  unless params.size == arity do return #[]
  withEnv env <| Meta.MetaM.run' <| Meta.withTransparency .all <|
    Meta.forallTelescopeReducing info.type fun xs result => do
      unless xs.size == params.size do return #[]
      let mut slots := #[]
      for i in [:xs.size + 1] do
        let formal := params[i]?.getD type.getForallBody |>.consumeMData
        unless (formal.find? (·.isAny)).isSome do continue
        let index := if i < xs.size then some i else none
        let t ← if let some x := xs[i]? then Meta.inferType x else pure result
        let mut pending := [(formal, t, ([] : List Nat))]
        while let (a, b, path) :: rest := pending do
          pending := rest
          let a := a.consumeMData
          let b ← Meta.whnf b.consumeMData
          if a.isAny then
            if ← opaqueType env b then slots := slots.push ⟨index, formal, path.reverse⟩
          else if a.isForall && b.isForall then
            pending := (a.bindingDomain!, b.bindingDomain!, 0 :: path) :: pending
            unless b.bindingBody!.hasLooseBVars do
              pending := (a.bindingBody!, b.bindingBody!, 1 :: path) :: pending
          else if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
            for u in a.getAppArgs, v in b.getAppArgs, j in [:a.getAppNumArgs] do
              if (u.find? (·.isAny)).isSome then pending := (u, v, j :: path) :: pending
      return slots

private def gatherTypes (views : Array BaseViews) (base : BaseProgram)
    (caseParams : Std.HashMap Name (Array CaseParameter)) (casts : Std.HashMap Name (Array SlotCast)) : CoreM TypeFacts := do
  let mut facts : TypeFacts := {}
  let mut todo := base.decls.foldl (fun ns d => d.refs.types.toList ++ ns) Hpl.Layout.madeHeads
  for d in base.decls do
    for c in casts.getD d.decl.name #[] do todo := typeRefs c.target todo
    for p in caseParams.getD d.decl.name #[] do
      for (_, t) in p.types do todo := typeRefs t todo
  for c in base.ctors do todo := c.induct :: todo
  for q in base.intrinsics do todo := typeRefs q.baseType todo
  while let n :: tail := todo do
    todo := tail
    if facts.heads.contains n || n == ``lcAny || n == ``lcErased || n == ``lcVoid then continue
    let some (env, owner, ci) ← baseConstantEnv? views base.moduleName n
      | throwError "leaner: missing type metadata for `{n}` while importing `{base.moduleName}`"
    let (head, cs) ← withEnv env do
      let levelParams := ci.levelParams
      let type ← getOtherDeclBaseType n (levelParams.map Level.param)
      let impure ← nameToImpureType n
      let simple : TypeHead := { type, levelParams, impure }
      let .inductInfo iv := ci | return (simple, #[])
      if type.isErased || (← Meta.MetaM.run' <| Meta.isPropFormerType iv.type) then return (simple, #[])
      let trivial ← hasTrivialStructure? n
      let impureTrivial ← hasTrivialImpureStructure? n
      let implementation ← (Compiler.getImplementedBy? env (mkCasesOnName n)).mapM fun _ => do
        let some (.inductInfo impl) := env.find? (n ++ `_impl)
          | throwError "leaner: missing implementation of `{n}`"
        unless Import.mirrorsInductive iv impl do
          throwError "leaner: `{impl.name}` does not mirror the constructors of `{n}`"
        return impl.name
      let ctors := iv.ctors.toArray
      let cs ← ctors.mapM fun name => do
        let some (ctorEnv, ctorOwner, .ctorInfo info) ← baseConstantEnv? views base.moduleName name
          | throwError "leaner: missing constructor `{name}` of `{n}`"
        unless owner == ctorOwner && info.induct == n && env.find? name == some (.ctorInfo info) do
          throwError "leaner: conflicting constructor `{name}` of `{n}` in `{owner}`"
        withEnv ctorEnv do
          let type ← getOtherDeclBaseType name (info.levelParams.map Level.param)
          let slots ← opaqueSlots ctorEnv name type (info.numParams + info.numFields)
          return { info, type, layout := ← getCtorLayout name, opaqueSlots := slots : Constructor }
      let placeKinds := if Import.implCells env iv then none else some (Import.tyKinds iv.type iv.numParams)
      return ({ simple with ctors, trivial, impureTrivial, implementation, placeKinds }, cs)
    facts := { facts with heads := facts.heads.insert n head }
    todo := typeRefs head.type todo
    if (Primitive.contract? n).any (·.test?.isSome) then todo := ``Bool :: todo
    if let some impl := head.implementation then todo := impl :: todo
    for c in cs do
      facts := { facts with ctors := facts.ctors.insert c.info.name c }
      todo := typeRefs c.type todo
  for c in base.ctors do
    unless facts.ctors.contains c.name do
      throwError "leaner: missing constructor metadata for `{c.name}` in `{c.owner}`"
  return facts

private def publicBoxed? (env : Environment) (name : Name) : Option (Compiler.LCNF.Signature .impure) :=
  let key : Compiler.LCNF.Signature .impure := { (default : Compiler.LCNF.Signature .impure) with name := mkBoxedName name }
  findExtEntry? env impureSigExt name (fun sigs _ => sigs.binSearch key fun a b => a.name.quickLt b.name)
    (fun sigs _ => sigs.find? key.name)

private def gatherAbi (origins : Std.HashMap Name BaseOrigin) (base : BaseProgram) :
    CoreM (Std.HashMap Name AbiEntry) := do
  let mut entries := {}
  for d in base.decls do
    let n := d.decl.name
    let some origin := origins[n]? | throwError "leaner: no base origin for `{n}`"
    let priv := origin.env
    let publicSig? := if d.publicSignature?.isSome then getSigCore? origin.publicEnv impureSigExt n else none
    let impureSig? := origin.impureSig? n
    if let (some p, some q) := (publicSig?, impureSig?) then
      unless p == q do throwError "leaner: conflicting public and private impure signatures of `{n}` in `{d.owner}`"
    let attrs := Hpl.Import.NameAttrs.of priv n (d.owner == base.moduleName)
    let declared := priv.contains n
    let source := if declared then n else Prim.specOrigin n
    let attrs := { attrs with cold := attrs.cold || (source != n && coldAttr.hasTag priv source) }
    let noinline := d.decl.noinlineAttr || Compiler.hasNoInlineAttribute priv n ||
      (source != n && Compiler.hasNoInlineAttribute priv source)
    let taggedReturn := taggedReturnAttr.hasTag priv n
    if taggedReturn && !(d.decl.value matches .extern _) then
      throwError "leaner: @[tagged_return] on non-extern declaration `{n}` in `{d.owner}`"
    let symbol ← match CSym.symbolIn origin.publicEnv priv n with
      | .ok s => pure s
      | .error e => throwError e
    let boxedSymbol := CSym.stem origin.publicEnv priv (mkBoxedName n)
    let boxed := publicSig?.bind fun _ => publicBoxed? origin.publicEnv n
    let published := attrs.isLocal && origin.publicEnv.mainModule == d.owner &&
      origin.publicEnv.header.isModule && publicSig?.isSome
    let generated := !published && !d.decl.params.isEmpty && (d.decl.value matches .code _) &&
      !attrs.init && !attrs.isExtern && attrs.exportName.isNone && attrs.cffi.isNone && !declared
    let slots ← match d.decl.value with
      | .extern data =>
        if attrs.runtime && attrs.cffi.isNone && (getExternEntryFor data `c matches some (.standard ..)) then
          opaqueSlots priv n d.decl.type d.decl.params.size
        else pure #[]
      | .code _ => pure #[]
    entries := entries.insert n {
      symbol, boxedSymbol, attrs, taggedReturn, publicSig?, impureSig?, publicBoxed? := boxed, noinline, generated
      opaqueSlots := slots }
  return entries

def gatherInput (target : Name) (views : Array BaseViews) (extraRoots : Array BaseRoot := #[])
    (providers : Array BaseDecl → Array BaseRoot := fun _ => #[])
    (link : BaseLink := fun _ _ _ _ => none) : CoreM Input := do
  let (base, origins) ← gatherBaseOrigins target views extraRoots primitiveRefs providers link
  let mut prefixes : Std.HashSet String := {}
  for v in views do
    for env in #[v.publicEnv, v.privateEnv] do
      let pkg? ← if let some i := env.getModuleIdx? target then pure (env.getModulePackageByIdx? i)
        else if env.mainModule == target then pure env.getModulePackage? else continue
      prefixes := prefixes.insert (mkPackageSymbolPrefix pkg?)
  let [pkgPrefix] := prefixes.toList | throwError "leaner: missing or conflicting package for `{target}`"
  let caseParams ← gatherCaseParams origins base
  let slotCasts ← gatherSlotCasts origins base
  let types ← gatherTypes views base caseParams slotCasts
  return { base, pkgPrefix, caseParams, slotCasts, types, abi := ← gatherAbi origins base }

end Hpl.Typed
