module

public import Hpl.Driver.Mid
public import Hpl.Base.Options
import Hpl.Driver.Driver.Source
import Leaner.Annot.Ext
import Hpl.Front.CSym
import Hpl.Front.IRKey
import Hpl.Front.IRUtil
import Hpl.Front.Import.Code
public import Hpl.Front.Import.Program
import Hpl.Front.Layout.Heads
import Lean.Compiler.IR.EmitUtil
import Lean.Compiler.CSimpAttr
import Lean.Compiler.NameMangling
import Gear.Dedup
import Hpl.Front.Import.LiveFact
import Hpl.Front.Import.RtStore
import Hpl.Pass.Acc
import Hpl.Pass.Fuse.Rep
import Hpl.Pass.Hoist
import Hpl.Pass.OpenPrim
import Hpl.Pass.ParJoin
import Hpl.Pass.RCTab
import Hpl.Pass.StrRun
import Lean.Compiler.LCNF.AuxDeclCache
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.ModPkgExt
import Lean.Compiler.ExternAttr
import Hpl.Front.IR.ClosureAbi
import Hpl.Back.Startup
import Hpl.Back.RtC
public import Hpl.Base.Platform
import Lean.Compiler.InitAttr

open Leaner
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

private def byName (m : Std.HashMap Name α) : List (Name × α) := (m.toArray.qsort fun a b => Name.quickLt a.1 b.1).toList

private def byNameA (xs : Array (Name × α)) : Array (Name × α) := xs.qsort fun a b => Name.quickLt a.1 b.1

structure PassHelpers where
  fuse : List Name
  version : List Name
  hoist : List Name
  borrow : List Name
  string : List Name

def passHelpers : PassHelpers :=
  { fuse := Fuse.introduced, version := dedup (Version.introduced ++ Narrow.introduced ++ OpenPrim.introduced)
    hoist := Hoist.introduced, borrow := RC.borrowedGets.map (·.2.1), string := dedup (StrRun.introduced ++ Acc.introduced) }

def PassHelpers.names (h : PassHelpers) : List Name :=
  dedup (h.fuse ++ h.version ++ h.hoist ++ h.borrow ++ h.string)

def PassHelpers.gather (h : PassHelpers) (env : Environment) (cfg : Hpl.Options.FrontCfg)
    (hpl : Std.HashSet Name) (exts : List Name → CoreM (List ExtFn)) : CoreM Pre := do
  let byName := extMap (← exts h.names)
  let rows (ns : List Name) : CoreM (List ExtFn) := ns.mapM fun n => do
    let some e := byName[n]? | throwError "leaner: missing or conflicting external entry for pass helper `{n}`"
    pure e
  return { fexts := ← rows h.fuse, vexts := ← rows h.version, hexts := ← rows h.hoist,
           bexts := ← rows h.borrow, sexts := ← rows h.string, planar := [],
           hplNames := hpl.toArray.qsort Name.quickLt |>.toList,
           csimps := ((Lean.Compiler.CSimp.ext.getState env).map.toList.map fun (f, e) => (f, e.toDeclName)).mergeSort fun a b => Name.quickLt a.1 b.1 || (a.1 == b.1 && Name.quickLt a.2 b.2),
           rtHpl := cfg.rtHpl, bignum := cfg.bignum }

def gatherPlatform (io : Hpl.Io.Ctx) (o : Hpl.Options.Config) : CoreM (Option Platform.Platform) := do
  unless o.front.rtHpl do return none
  match ← Platform.find? io (o.link.platform.getD (o.target.platforms.headD "linux")) with
  | .ok p => return some p
  | .error e => throwError "leaner: --platform: {e}"

def Pre.withPlatform (pre : Pre) : Option Platform.Platform → Pre
  | none => pre
  | some p => { pre with rtPlatform := p.name, rtMissing := RtC.missing p.provides }

private def Pre.compute (imp : Import.Imported) (sel : Abi.Selection) : CoreM Pre := do
  let inp := imp.inp
  let pre ← passHelpers.gather (← getEnv) inp.cx.cfg inp.hpl fun ns => return (← Import.extFns inp {} ns).1
  return { pre with
    planar := (sel.planar.toArray.qsort fun a b => a.1 < b.1).toList,
    refinedBase := byName imp.refinedBase, lateCopies := byName imp.clone.lateCopies,
    lateInstCopies := byName imp.clone.lateInstCopies,
    csimpCopies := byName inp.subst.csimpCopies, csimpMade := byName inp.subst.csimpMade,
    csimpLoops := inp.subst.csimpLoops, csimpSkip := inp.subst.csimpSkip.toList.map (·.1) }

def retryTables (taken : Std.HashSet Name) (subst : Import.Subst) (cloned : Array Name) : Mid.Retry :=
  let owner : Std.HashMap Name Name := subst.csimpMade.fold (fun m n h => m.insert n h) (subst.csimpCopies.fold (fun m h _ => m.insert h h) {})
  { csimpOwner := byNameA owner.toArray, csimpCopies := (subst.csimpCopies.fold (fun a h _ => a.push h) #[]).qsort Name.quickLt,
    csimpSkip := subst.csimpSkip, cloneSkip := subst.cloneSkip,
    clones := cloned.map fun g => (g, Import.cloneName taken g) }

private def closureEntry? (env penv : Environment) (n : Name) : Option (Bool × String × Nat) := do
  let sig ← Compiler.LCNF.getSigCore? env Compiler.LCNF.impureSigExt n
  let ps := sig.params
  let scalar := Compiler.LCNF.ImpureType.Lean.Expr.isScalar
  let boxed := boxedEntry ps.size (scalar sig.type) (ps.any (fun p => scalar p.type || p.borrow || p.type.isVoid) || isExtern env n)
  let sym ← if boxed then some (CSym.stem env penv (Name.mkStr n "_boxed")) else (CSym.symbolIn env penv n).toOption
  return (boxed, sym, ps.size)

def Pre.withEntries (pre : Pre) (p0 : Program) (clos : List (Name × String × Nat)) (toolchain : Name → Bool) : Pre :=
  let tcConsts := p0.exts.filterMap fun e => match e.kind with
    | .const .. => if toolchain e.name then some e.name else none
    | _ => catchall% none
  { pre with clos := clos.mergeSort fun a b => Name.quickLt a.1 b.1 || a.1 == b.1, tcConsts := tcConsts.mergeSort Name.quickLt |>.eraseDups }

def leanLifts (env : Environment) : NameSet :=
  (auxDeclCacheExt.toEnvExtension.getState env).2.foldl (fun ns k n =>
    if k.pu == .pure then ns.insert n else ns) {}

def passFacts (p0 : Program) (pre : Pre) (locals : NameSet) (factOf : Name → PassCache.NameFact)
    (origins : Std.HashMap Name Name := {}) : PassCache.Facts :=
  let decls := pre.bakeAux ++ p0.decls
  let names := decls.foldl (fun ns d => d.made.foldl (fun ns (n, _) => addNameAndPrefixes ns n) ns) (PassCache.names p0)
  let names := locals.foldl addNameAndPrefixes (PassCache.preNames pre names)
  let names := names.foldl (fun ns n => (origins[n]?).elim ns (addNameAndPrefixes ns)) names
  let sources := decls.foldl (init := origins) fun m d =>
    if d.made.isEmpty then m else m.insertIfNew d.name (origins.getD d.origin d.origin)
  let rows := names.toList.map fun n => (n, factOf n)
  let raw := Std.HashMap.ofList rows
  let rec leanDiv : Name → Bool
    | .anonymous => false
    | n@(.str p _) | n@(.num p _) => raw[n]?.any (·.div) || leanDiv p
  let sourceFact (n : Name) (fact : PassCache.NameFact) := { fact with div := leanDiv n }
  let tab := rows.map fun (n, fact) =>
    match sources[n]? with
    | none => (n, sourceFact n fact)
    | some b => (n, (raw[b]?).elim fact fun base => fact.inheritFlags (sourceFact b base))
  let roots := rows.filterMap fun (n, _) => sources[n]?.map (n, ·)
  let facts : PassCache.Facts := { tab, locals := locals.toList, origins := roots }
  let ix := facts.index.forDecls decls
  { facts with tab := tab.map fun (n, fact) => (n, ix.tab.getD n fact) }

def trustedDefinition (a : Import.NameAttrs) (fact : PassCache.NameFact) : Bool :=
  !a.isLocal && a.runtime && !a.isExtern && a.extern.isNone && a.cffi.isNone &&
    a.implementedBy.isNone && a.exportName.isNone && !a.init &&
    fact.present && fact.total && fact.noEffect && !fact.div && !fact.noinline

private def externalDefinitions (env : Environment) (p : Program) (pre : Pre) (facts : PassCache.Facts) : List Name :=
  let ix := facts.index
  (Prim.definitionRows.flatMap (·.names)).filterMap fun f => do
    let e ← p.ext? f
    guard (e.kind matches .lean _)
    let n := Prim.base f
    let idx ← env.getModuleIdxFor? n
    guard (Startup.toolchain env.header.moduleNames[idx.toNat]! && !pre.csimps.any (·.1 == n))
    guard (trustedDefinition (Import.NameAttrs.of env n false) (← ix.find? n))
    return e.name

def passInputs (imp : Import.Imported) (p0 : Program) (sel : Abi.Selection) (bake : Pre → CoreM Pre := pure) : CoreM (PassCache.Facts × Pre) := do
  let env ← getEnv
  let penv ← if env.header.isModule then Import.privateEnv else pure env
  let clos := p0.decls.filterMap fun d => do
    guard (!d.internal && d.global.isNone && Import.isLocal env d.name)
    let (_, s, k) ← closureEntry? env penv d.name
    if k == 0 then none else some (d.name, s, k)
  let pre ← bake ((← Pre.compute imp sel).withEntries p0 clos fun n =>
    (env.getModuleIdxFor? n).any (fun i => Startup.toolchain env.header.moduleNames[i.toNat]!) && !hasInitAttr env n)
  let rt := imp.rt.facts
  let lifted := leanLifts env
  let factOf (n : Name) : PassCache.NameFact :=
    let f := match rt[n]? with
      | some f => if env.contains n then liveFact env n else { f with present := false }
      | none => liveFact env n
    { f with noinline := f.noinline || (env.header.isModule && hasNoInline penv n), lifted := lifted.contains n }
  let locals := (← getLocalImpureDecls).foldl (·.insert ·) ({} : NameSet)
  let facts := passFacts p0 pre locals factOf
  return (facts, { pre with primitiveDefs := externalDefinitions env p0 pre facts })

def leanIRFacts (env : Environment) : Array (Name × Array Name) × Array Name := Id.run do
  let irs := (IR.declMapExt.getState env).foldl (fun a _ d => a.push d) (#[] : Array IR.Decl)
  let mut roots : Array Name := #[]
  for d in irs do
    if (getExportNameFor? env d.name).isSome || isIOUnitInitFn env d.name || isIOUnitBuiltinInitFn env d.name then roots := roots.push d.name
    for f in (getInitFnNameFor? env d.name).toList do roots := roots.push f
  return (irs.map fun d => (d.name, IR.collectUsedDecls env [d]), roots)

private partial def flat (ty : Lean.Expr) : CoreM Bool := do
  let ty := ty.consumeMData
  let env ← getEnv
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  let .const c _ := fn | return false
  if [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64, ``ISize, ``Float, ``Float32, ``Bool, ``Char,
      ``Nat, ``Int, ``FloatArray, ``ByteArray, ``Unit, ``PUnit].contains c then return true
  if c == ``Array then
    match args[0]? with
    | some e => match e.consumeMData.getAppFn with
      | .const s _ => return unboxedAttr.hasTag env s || cLayoutAttr.hasTag env s
      | _ => return false
    | none => return false
  let some (.inductInfo iv) := env.find? c | return false
  let [ctor] := iv.ctors | return false
  if iv.isRec || iv.numIndices != 0 || args.size != iv.numParams then return false
  let some (.ctorInfo ci) := env.find? ctor | return false
  let mut t := ci.type.instantiateLevelParams ci.levelParams (fn.constLevels!)
  for a in args do
    let .forallE _ _ b _ := t | return false
    t := b.instantiate1 a
  while true do
    let .forallE _ d b _ := t | break
    if d.hasLooseBVars || !(← flat d) then return false
    t := b
  return true

private partial def walkable (ty : Lean.Expr) (seen : List Name := []) : CoreM Bool := do
  let ty := ty.consumeMData
  let env ← getEnv
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  let .const c _ := fn | return false
  if [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64, ``ISize, ``Float, ``Float32, ``Bool, ``Char,
      ``Nat, ``Int, ``String, ``FloatArray, ``ByteArray, ``Unit, ``PUnit].contains c then return true
  if c == ``Array then
    match args[0]? with
    | some e => return (← walkable e seen)
    | none => return false
  if [``Thunk, ``Task].contains c then return false
  if seen.contains c then return true
  let some (.inductInfo iv) := env.find? c | return false
  if iv.numIndices != 0 || args.size != iv.numParams || iv.isUnsafe then return false
  for ctor in iv.ctors do
    let some (.ctorInfo ci) := env.find? ctor | return false
    let mut t := ci.type.instantiateLevelParams ci.levelParams (fn.constLevels!)
    for a in args do
      let .forallE _ _ b _ := t | return false
      t := b.instantiate1 a
    while true do
      let .forallE _ d b _ := t | break
      if d.hasLooseBVars then return false
      unless (← Meta.MetaM.run' (Meta.isProp d <||> Meta.isType d)) do
        if !(← walkable d (c :: seen)) then return false
      t := b.instantiate1 (mkConst ``Unit)
  return true

def joinParamFacts (ps : List Lean.Expr) : CoreM (List (Bool × Bool)) := do
  if ps.length < 2 then return []
  (ps.drop (ps.length - 2)).mapM fun t => do
    if ← flat t then return (true, true) else return (false, ← walkable t)

def ownJoinFacts (base : Name) : CoreM (Option (List (Bool × Bool))) := do
  let some md ← Import.monoDecl? base | return none
  some <$> joinParamFacts ((md.params.toList.filter (·.type != .const ``lcVoid [])).map (·.type))

def joinsOf (hide : Fresh.Hide) (p0 : Program) (query : Name → CoreM (Option (List (Bool × Bool)))) :
    CoreM (Std.HashMap Name (Option (List (Bool × Bool)))) := do
  let mut joins : Std.HashMap Name (Option (List (Bool × Bool))) := {}
  for d in p0.decls do
    let base := hide.name d.origin
    if Par.spec? base != some .join then continue
    unless joins.contains base do joins := joins.insert base (← query d.origin)
  return joins

private partial def holdsFn (seen : Std.HashMap Name Lean.Expr) (t : Lean.Expr) : MetaM Bool := do
  let t := t.consumeMData
  if t.isSort || t.isConstOf ``lcErased || t.isConstOf ``lcVoid then return false
  let prop ← try Meta.isProp t catch _ => pure false
  if prop then return false
  if t.isForall then return true
  let .const c us := t.getAppFn | return true
  if let some prev := seen[c]? then return prev != t
  let seen := seen.insert c t
  let args := t.getAppArgs
  let env ← getEnv
  match env.find? c with
  | some (.inductInfo i) =>
    i.ctors.anyM fun k => do
      let some (.ctorInfo ci) := env.find? k | return true
      if ci.levelParams.length != us.length || args.size < ci.numParams then return true
      let mut type := ci.type.instantiateLevelParams ci.levelParams us
      for arg in args[:ci.numParams] do
        let .forallE _ _ b _ := type.consumeMData | return true
        type := b.instantiate1 arg
      Meta.forallTelescope type fun xs _ =>
        xs.anyM fun x => do
          holdsFn seen (← Meta.inferType x)
  | some (.defnInfo d) =>
    if d.levelParams.length != us.length then return true
    holdsFn seen ((d.value.instantiateLevelParams d.levelParams us).beta args)
  | _ => return true

def callFnEvidence (g : Name) (keep : List Bool) (fallback : CoreM (Option (List Lean.Expr × Lean.Expr))) :
    CoreM (Option Mid.CallFns) := do
  let classify (ps : List Lean.Expr) (r : Lean.Expr) : MetaM (Option Mid.CallFns) := do
    unless ps.length == keep.length do return none
    let lctx ← getLCtx
    let params ← (ps.zip keep).mapM fun (t, passed) => do
      unless passed do return none
      if t.hasLooseBVars || t.hasAnyFVar (fun x => !lctx.contains x) then return some true
      return some (← holdsFn {} t)
    let erased := (r.find? fun t => t.isConstOf ``lcErased || t.isConstOf ``lcAny).isSome
    let resultFree := !r.hasFVar && !r.hasLooseBVars && !erased && !(← holdsFn {} r)
    return some { params, resultFree }
  let source ← (do
    let some ci := (← getEnv).find? g | return none
    Meta.forallTelescopeReducing ci.type fun xs r => do
      unless xs.size == keep.length do return none
      classify (← xs.toList.mapM Meta.inferType) r : MetaM _).run'
  if source.isSome then return source
  let some (ps, r) ← fallback | return none
  (classify ps r).run'

private def argFns (g : Name) : CoreM (Option Mid.CallFns) := do
  let some sig ← Import.impureSig? g | return none
  let keep := sig.params.toList.map (·.type != ImpureType.void)
  callFnEvidence g keep do
    let some d ← Import.monoDecl? g | return none
    let rec peel : Nat → Lean.Expr → Lean.Expr
      | k + 1, .forallE _ _ b _ => peel k b
      | _, e => e
    return some (d.params.toList.map (·.type), peel sig.params.size d.type)

private def unboxedRows (names : List Name) : Layout.OfM (Array String) := do
  let mut rows := #[]
  for n in names.mergeSort (·.toString < ·.toString) do
    let t := Lean.Expr.const n []
    let lay ← Layout.Of.query t
    match lay.lay with
    | some st@(.struct ..) =>
      let a ← Layout.Of.query (mkApp (.const ``Array []) t)
      let arr := if a.lay matches some (.arr _) then "contiguous" else "cells"
      let bytes := ((← Layout.Of.sizeOf? st).map (toString ·.1)).getD "-"
      rows := rows.push s!"unboxed\t{t}\tby-value\tbytes={bytes}\tarray={arr}"
    | _ => rows := rows.push s!"unboxed\t{t}\tcell\tbytes=-\tarray=cells"
  return rows

def explainUnboxed (heads : List TypeHead) (cx : Layout.Ctx) (memo : Layout.Memo) : CoreM Unit := do
  let names := Import.unboxedAttrs (← getEnv)
  if names.isEmpty then return
  let mut cx := cx
  if names.any (!cx.decls.unboxed ·) then
    let all ← Layout.collectHeads cx.pol names heads
    cx := { cx with decls := .ofHeads all }
  match ((unboxedRows names).runIn cx { toMemo := memo }).1 with
  | .ok rows => for row in rows do Hpl.Io.eline row
  | .error (.need q) => throwError "leaner: missing layout data for {Lower.queryHead q} in unboxed report"
  | .error (.fail why) => throwError "leaner: unboxed report: {why}"

def gatherReports (front : Mid.Front) (positions : Bool) : CoreM Mid.Front := do
  let env ← getEnv
  let ranges ← if positions then readPositions (front.info.map (·.1)) (all := true) else pure {}
  let mut attrs : Array Expect.Line := #[]
  for (n, ps) in (env.constants.map₂.toList.filterMap fun (n, _) => (expectParam.getParam? env n).bind fun cs =>
      let ps := ExpectClause.budgets cs; if ps.isEmpty then none else some (n, ps)).toArray.qsort (·.1.toString < ·.1.toString) do
    let no := ((← Lean.findDeclarationRanges? n).map (·.range.pos.line)).getD 0
    attrs := attrs.push { no, fn := n.toString, limits := ps }
  return { front with
    rangeOrder := ranges.order, rangeLines := byNameA ranges.data.toArray,
    fusedAttr := (fusedAttr.ext.getState env).toList.filter (Compiler.hasInlineAttribute env ·), expectAttrs := attrs }

def gatherFront (lib : LibTable) (modName : Name) (imp : Import.Imported) (p0 : Program) (scope : Option (Array Name)) (facts : PassCache.Facts) (pre : Pre)
    (o : Options.Config) (hpl : String) (sel : Abi.Selection) (positions : Bool) : CoreM Mid.Front := do
  let p0 ← Layout.heads { flags := o.front.toLayoutPolicy } p0
  let env ← getEnv
  let penv ← if env.header.isModule then Import.privateEnv else pure env
  let locals : NameSet := facts.locals.foldl (·.insert ·) {}
  let mut info : Array (Name × Mid.NameInfo) := #[]
  for (n, _) in facts.tab do
    let edge ← if o.edges then pure (some {
        root := ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)).map (·.getRoot),
        lean := env.contains n || (← Import.impureSig? n).isSome, argFns := ← argFns n, isWrite := OneWalk.isWrite env n }) else pure none
    info := info.push (n, {
      contains := env.contains n, isLocal := Import.isLocal env n, isLocalM := ← Import.isLocalM n, symbol := CSym.symbolIn env penv n,
      impureLocal := locals.contains n, edge })
  let cfg : Pipeline.Cfg := { facts, pre, lib }
  let joins ← joinsOf (Pipeline.hideOf cfg p0) p0 ownJoinFacts
  let (leanIR, leanRoots) := leanIRFacts env
  let copies := !(← Import.copiesWhole)
  let mut monos : Std.HashMap Name (Option String) := {}
  let bases := p0.decls.filterMap (·.madeAs .lib)
  for g in facts.locals ++ (if copies then bases else []) do
    unless monos.contains g do monos := monos.insert g (← Abi.monoSig g)
  let boxed := p0.decls.toArray.filterMap fun d => do
    guard (!d.internal && d.global.isNone && Import.isLocal env d.name)
    let (true, s, _) ← closureEntry? env penv d.name | none
    return (d.name, s)
  gatherReports {
    modName, mainMangle := env.mainModule.mangle "", pkgPrefix := mkPackageSymbolPrefix env.getModulePackage?, p0, scope, facts, pre,
    info := info.qsort (fun a b => Name.quickLt a.1 b.1), tgt := o.target, hplHash := hpl, exportsCopies := copies,
    refinedOut := byNameA (imp.refinedOut.fold (fun a f (ps, r) => a.push (f, (ps.push r).mapM Abi.shapeOf)) #[]),
    ffiExports := imp.ffi, joins := byNameA joins.toArray, leanIR, leanRoots, exported := (facts.locals.filter fun n => (getExportNameFor? env n).isSome).toArray,
    kept := imp.clone.kept, abiImported := (sel.workers.fold (fun a k _ => a.push k) sel.same.keys.toArray).qsort (· < ·),
    hplGlobals := sel.index.globals.toArray.qsort (· < ·),
    monos := byNameA monos.toArray, sums := imp.sums, boxed := byNameA boxed } positions

end Hpl.Driver
