module

public import Hpl.Driver.Typed.Abi
public import Hpl.Driver.Driver.Facts
public import Hpl.Driver.Driver.Source
import Gear.Graph
import Hpl.Back.ConstEval
import Hpl.Back.Startup
import Hpl.Driver.Driver.CSimpLogical
import Hpl.Driver.Driver.Diag
import Hpl.Driver.Typed.Callbacks
import Hpl.Driver.Typed.Runtime
import Hpl.Driver.RepReport
import Hpl.Front.CSym
import Hpl.Front.Fresh
import Hpl.Front.Import.Clone
import Hpl.Front.Import.LiveFact
import Hpl.Front.Import.Monad
import Hpl.Front.Import.Ty
import Hpl.Front.PrimSym
import Hpl.Front.Typed.ArrayTraversal
import Hpl.Front.Typed.Specialize
import Hpl.Pass.Lower
import Hpl.Pass.Unique.Facts
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.NameMangling

public section

namespace Hpl.Typed

open Lean Hpl.Driver

structure Auxiliary where
  name : Name
  symbol : String
  boxed? : Option String
  params : List (Ty × Bool)
  voids : List Nat
  result : Ty
  arguments : List (Option Nat)

open Compiler.LCNF in
private def forwarding? (env : Environment) (abi : AbiEntry) : Option Auxiliary := do
  let source ← abi.publicSig?
  let decls := impureExt.getState env
  let d ← decls.find? source.name
  guard (d.toSignature == source && !source.params.isEmpty)
  let .code (.let call (.return x)) := d.value | none
  let .fap name args := call.value | none
  guard (x == call.fvarId && call.type == source.type && isDeclPublic env name)
  guard ((baseExt.getState env).find? name |>.isNone)
  let worker ← decls.find? name
  let sig ← (impureSigExt.getState env).find? name
  guard (worker.toSignature == sig && (worker.value matches .code _) &&
    sig.type == source.type && !sig.params.isEmpty && sig.params.size == args.size)
  let mut params := #[]
  let mut voids := #[]
  let mut positions : FVarIdMap Nat := {}
  for p in sig.params, a in args, i in [:args.size] do
    if p.type == ImpureType.void then
      guard (a matches .erased)
      voids := voids.push i
      continue
    let .fvar id := a | none
    let q ← source.params.find? (·.fvarId == id)
    guard (p.type == q.type && p.borrow == q.borrow && !positions.contains id)
    positions := positions.insert id params.size
    params := params.push (← Import.ofImpure? p.type, p.borrow)
  let mut arguments := #[]
  for p in source.params do
    if p.type == ImpureType.void then continue
    let pos := positions.get? p.fvarId
    guard (pos.isSome || p.type == ImpureType.erased)
    arguments := arguments.push pos
  let symbol ← (CSym.symbol env name).toOption
  let boxed? ← ((impureSigExt.getState env).find? (mkBoxedName name)).mapM fun b => do
    guard (isDeclPublic env b.name && (decls.find? b.name).any (fun box =>
      (box.value matches .code _) && box.toSignature == b))
    ClosureEntry.checkBoxed sig b |>.toOption
    return CSym.stem env env b.name
  return { name, symbol, boxed?, params := params.toList, voids := voids.toList
           result := ← Import.ofImpureResult? sig.type, arguments := arguments.toList }

private def gatherAuxiliaries (env : Environment) (p : LiftedProgram) (a : Assembled) :
    Std.HashMap Name Auxiliary := Id.run do
  if env.mainModule != p.input.base.moduleName then return {}
  let mut providers : Std.HashMap Name (Name × Auxiliary) := {}
  for d in a.program.decls do
    if d.internal || d.global.isSome then continue
    let some abi := p.input.abi[d.name]? | continue
    unless abi.exportsBody && abi.publicSig?.any (·.name == d.name) do continue
    let some aux := forwarding? env abi | continue
    if providers[aux.name]?.any (fun (other, _) => other.lt d.name) then continue
    providers := providers.insert aux.name (d.name, aux)
  return Std.HashMap.ofList providers.values

private def Input.exportRequested (input : Input) (views : Array BaseViews) (roots : Array String) :
    Std.HashMap Name AbiEntry := Id.run do
  if roots.isEmpty then return input.abi
  let some view := views.find? (·.publicEnv.mainModule == input.base.moduleName) | return input.abi
  let wanted := Std.HashSet.ofArray roots
  let mut abi := input.abi
  for (n, entry) in input.abi do
    unless entry.generated && entry.attrs.isLocal && entry.publicSig?.isSome do continue
    let direct := wanted.contains entry.symbol || (entry.publicBoxed?.isSome && wanted.contains entry.boxedSymbol)
    if direct || (forwarding? view.publicEnv entry).any (fun a => wanted.contains a.symbol || a.boxed?.any wanted.contains) then
      abi := abi.insert n { entry with generated := false }
  return abi

structure Batch where
  private mk ::
  assembled : Assembled
  auxiliaries : Std.HashMap Name Auxiliary
  front : Mid.Front
  opts : Hpl.Options.Config
  lib : LibTable
  imports : Array (String × Name)
  mismatches : Array String

def passRoots : Array BaseRoot :=
  (passHelpers.names ++ ArrayTraversal.helpers).eraseDups.toArray.map fun name => { name, reason := "helper introduced by a pass" }

private def requireResult (modName : Name) (r : Except String α) : CoreM α :=
  match r with
  | .ok x => pure x
  | .error e => throwError "leaner: typed batch for `{modName}`: {e}"

private def Assembled.closures (a : Assembled) : Except String (List (Name × String × Nat)) := do
  let mut clos := []
  for d in a.program.decls do
    if d.internal || d.global.isSome || Lower.abiFixed d then continue
    let some result := a.entries.entries[d.name]? | throw s!"missing closure entry for `{d.name}`"
    let entry ← result
    unless entry.provider matches .exported _ do throw s!"unexpected closure provider for `{d.name}`"
    clos := (d.name, entry.symbol, entry.arity) :: clos
  return clos

private def Assembly.helper (cfg : Assembly) (p : LiftedProgram) (n : Name) : Except String ExtFn := do
  let some sig := p.signatures[n]? | throw s!"missing signature of pass helper `{n}`"
  cfg.external p (← Emit.external cfg.emit.facts sig)

private def Assembled.imports (a : Assembled) (p : LiftedProgram) (pre : Pre) :
    Except String (Array (String × Name)) := do
  let mut links : Std.HashMap String Name := {}
  let add (m : Std.HashMap String Name) (sym : String) (n : Name) := do
    if let some old := m[sym]? then
      if old != n then throw s!"conflicting providers `{old}` and `{n}` for {sym}"
    return m.insert sym n
  for e in (a.program.addExtDefaults pre.helperExts).exts do
    let n := e.name
    if (e.kind matches .static ..) || (p.annotation? n).isSome then continue
    let some abi := p.input.abi[n]? | throw s!"missing external provider of `{n}`"
    if abi.attrs.isLocal then continue
    match e.kind with
    | .lean sym | .const sym _ | .hpl sym .. => links ← add links sym n
    | _ => pure ()
    if let some (.ok entry) := a.entries.entries[n]? then
      if entry.provider matches .imported _ then links ← add links entry.symbol n
  return links.toArray.qsort fun a b => a.1 < b.1

private structure Bake where
  aux : List Hpl.Decl := []
  exts : Std.HashMap Name ExtFn := {}
  why : List (Name × String) := []

private def SiteAnalysis.bakeInputs (sites : SiteAnalysis) (cfg : Assembly) (a : Assembled) (lib : LibTable)
    (pre : Pre) : Except String Pre := do
  let p := sites.program
  let localExtern n := p.input.abi[n]?.any fun abi => abi.attrs.isLocal && abi.attrs.isExtern
  let (exts, _, roots) := ConstEval.bakeRoots lib localExtern a.program pre.helperExts
  let defined := a.program.declMap
  let names := (Gear.Graph.visit p.dependencies (roots.map (·, ())) fun n =>
    defined.contains n || !p.bodies.contains n).2.qsort Name.quickLt
  let pre := { pre with bake := true }
  if names.isEmpty then return pre
  let emit := { cfg.emit with boxed := a.entries.resolve }
  let inputs ← sites.foldEmitted emit names ({} : Bake) fun inputs n result => do
    let resolved := result.bind fun x => do return (x.decl, ← x.externs.mapM (cfg.external p))
    match resolved with
    | .error why => return { inputs with why := (n, why) :: inputs.why }
    | .ok (d, es) =>
      let mut extra := inputs.exts
      for e in es do
        if let some old := exts[e.name]? <|> extra[e.name]? then
          unless old.identical e do throw s!"conflicting external contracts for `{e.name}` in `{n}`"
        else extra := extra.insert e.name e
      return { inputs with aux := d :: inputs.aux, exts := extra }
  return { pre with bakeAux := inputs.aux.reverse, bakeWhy := inputs.why.reverse
                    bakeExts := inputs.exts.values.mergeSort fun a b => Name.quickLt a.name b.name }

private def argFns (p : LiftedProgram) (n : Name) : CoreM (Option Mid.CallFns) := do
  let some sig := p.signatures[n]? | return none
  let some entry := p.input.abi[n]? | return none
  let some abi := entry.impureSig? <|> entry.publicSig? | return none
  let keep := abi.params.toList.map (·.type != Compiler.LCNF.ImpureType.void)
  unless keep == sig.params.toList.map (·.role != .void) do return none
  callFnEvidence n keep (pure (some (sig.params.toList.map (·.view.logical), sig.result.logical)))

private def BaseDecl.kept? (d : BaseDecl) : Option (Name × Import.KeepReason) := do
  let limit ← d.provider.limit?
  return (d.decl.name, match limit with
    | .disabled => .disabled
    | .depth max => .depth max
    | .threshold n max => .interfaceRecord n max)

private def explainCopies (p : LiftedProgram) (prog : Hpl.Program) (workers : Std.HashMap Name Name)
    (kept : Array (Name × Import.KeepReason)) : CoreM Unit := do
  let reasons := kept.foldl (fun m (n, r) => m.insert n r.text) ({} : Std.HashMap Name String)
  let base := p.input.base
  let imports := base.decls.foldl (init := ({} : Std.HashMap Name BaseProvider)) fun m d =>
    if d.owner == base.moduleName || d.decl.params.isEmpty ||
        (d.provider == .source && !p.bodies.contains d.decl.name) then m
    else m.insert d.decl.name d.provider
  let mut rows := #[]
  for d in prog.decls do
    for target in p.dependencies.getD d.name [] do
      let g := workers.getD target target
      let some provider := imports[g]? | continue
      let decision ← match provider with
        | .annotation => continue
        | .source => pure s!"cloned\tcalls {target}"
        | .automatic => pure "kept\tsaturated call to an existing worker"
        | .hpl _ => pure <| "kept\t" ++ reasons.getD g "called through its interface"
        | .lean _ => pure <| "kept\t" ++ reasons.getD g "called through Lean's ABI"
      rows := rows.push s!"clone\t{d.name}\t{g}\t{decision}"
  for row in rows.qsort (· < ·) do Hpl.Io.eline row
  for (n, r) in kept do Hpl.Io.eline s!"kept-lib\t{n}\t{r.cls.name}\t{r.text}"

private def primitiveDefinitions (p : LiftedProgram) (facts : PassCache.Facts) (pre : Pre) : List Name :=
  let ix := facts.index
  p.input.base.decls.toList.filterMap fun d => do
    let n := d.decl.name
    guard (d.provider == .source && Startup.toolchain d.owner && (Prim.defOp n).isSome)
    guard (p.bodies.contains n && !pre.csimps.any (·.1 == n))
    let abi ← p.input.abi[n]?
    guard (!abi.generated && trustedDefinition abi.attrs (← ix.find? n))
    return n

private def valueData (data : List Place.LData) (t : Place.LTy) : Bool := Id.run do
  unless t.closed do return false
  let mut seen : Std.HashSet String := {}
  let mut todo := [t]
  while let ty :: rest := todo do
    todo := rest
    match ty with
    | .scalar | .leaf | .var _ [] => pure ()
    | .array elem => todo := elem :: todo
    | .data name args =>
      todo := args ++ todo
      if seen.contains name then continue
      let some d := data.find? (·.name == name) | return false
      seen := seen.insert name
      todo := d.ctors.flatMap (·.map (·.ty)) ++ todo
    | .fn .. | .var .. | .lam .. | .any | .never => return false
  return true

private def computedConstructor (types : TypeFacts) (env : Environment) (n : Name) : Bool := Id.run do
  let .str ctor "_override" := n | return false
  let some c := types.ctors[ctor]? | return false
  let some impl := types.heads[c.info.induct]?.bind (·.implementation) | return false
  let some h := types.heads[impl]? | return false
  let some physical := types.ctors[ctor ++ `_impl]? | return false
  let extra := physical.info.numFields - c.info.numFields
  return !c.info.isUnsafe && h.ctors[c.info.cidx]? == some physical.info.name &&
    (physical.layout.fieldInfo.take extra).all (fun f => f matches .scalar .. | .usize .. | .erased) &&
    env.getModuleIdxFor? n == env.getModuleIdxFor? ctor && Import.toolchainDecl env ctor &&
    Compiler.getImplementedBy? env ctor == some n

private def constructedData (p : LiftedProgram) (cfg : Assembly) (sourceOf : Name → Environment)
    (root : Name) : Bool := Id.run do
  let facts := cfg.emit.facts
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some sig := p.signatures[n]? | return false
    let src := sourceOf n
    if Import.blocksHoist src n then return false
    if let some entry := facts.abi[n]? then
      let a := entry.attrs
      if a.init || a.cffi.isSome || a.implementedBy.isSome then return false
      if sig.params.isEmpty && !p.internalConstants.contains n then
        unless !a.isLocal && (Transport.checkBoundary facts n none sig.result.storage).toOption.any
            (·.access == .constRead) do return false
        continue
      if computedConstructor p.input.types src n then continue
    unless sig.safe && !cfg.casts.contains n do return false
    if let some body := p.bodies[n]? then
      let some calls := p.dataCalls? cfg body (privateCopy := true) | return false
      todo := calls ++ todo
    else
      unless (Provenance.primitive? n facts.abi[n]? facts.standard[n]?).any
          (fun row => row.op matches .num .. | .conv .. | .int .. | .float ..) do return false
  return true

private def checkPrivateConstants (p : LiftedProgram) (cfg : Assembly) (sourceOf : Name → Environment)
    (roots : List Name) : CoreM Unit := do
  if roots.isEmpty then return
  let facts := cfg.emit.facts
  for n in Gear.Graph.reach p.dependencies roots do
    if p.input.types.ctors.contains n && !facts.abi.contains n then continue
    let some sig := p.signatures[n]? | throwError "leaner: missing dependency `{n}` of private constant"
    unless sig.safe && !cfg.casts.contains n && !Import.blocksHoist (sourceOf n) n do
      throwError "leaner: unsafe dependency `{n}` of private constant"
    if let some entry := facts.abi[n]? then
      let a := entry.attrs
      if a.init || a.cffi.isSome || a.implementedBy.isSome then
        throwError "leaner: cannot copy private constant depending on `{n}`"
    unless p.bodies.contains n do
      let sym := Provenance.runtimeSymbol? facts.abi[n]? facts.standard[n]?
      unless sym.any (fun s => (Prim.bySym? s).any (fun row => !(row.op matches some (.ref _))) &&
          !Prim.ioSyms.any (·.sym == s)) do
        throwError "leaner: unknown external dependency `{n}` of private constant"

private def gatherPassFront (platform : Option Platform.Platform) (sites : SiteAnalysis) (env : Environment) (sources : Std.HashMap Name Environment)
    (cfg : Assembly) (a : Assembled) (o : Hpl.Options.Config) (lib : LibTable) :
    CoreM Mid.Front := do
  let p := sites.program
  let modName := p.input.base.moduleName
  let p0 := a.program
  let workers := p.workerOrigins
  let kept := p.input.base.decls.filterMap BaseDecl.kept?
  if o.out.explain then explainCopies p p0 workers kept
  if (o.out.timings || o.out.explain) && !kept.isEmpty then
    Hpl.Io.eline ((if o.out.timings then "time\t" else "") ++ Import.keptLine kept)
  let sourceOf := fun n => sources.getD (workers.getD n n) env
  let owners := p.input.base.decls.foldl (fun m d => m.insert d.decl.name d.owner) ({} : Std.HashMap Name Name)
  let mut privateRoots := []
  for d in p0.decls do
    unless p.internalConstants.contains d.name do continue
    if p.input.abi[d.name]?.any (·.publicSig?.isNone) && !(o.front.rtHpl && owners[d.name]?.any Startup.toolchain) then
      unless constructedData p cfg sourceOf d.name do
        unless cfg.places[d.ret.key]?.any (valueData cfg.ldata) do
          throwError "leaner: cannot duplicate private constant `{d.name}`"
        privateRoots := d.name :: privateRoots
    let src := sourceOf d.name
    unless Import.pureFn src d.name do throwError "leaner: cannot copy effectful constant `{d.name}`"
    if let some n := (Import.prims d.body).find? (Import.blocksHoist src) then
      throwError "leaner: cannot copy constant `{d.name}` calling `{n}`"
  checkPrivateConstants p cfg sourceOf privateRoots
  let hpl := owners.fold (fun s n _ => if Fresh.hplLike n then s.insert n else s) (Import.hplNames env)
  let pre ← passHelpers.gather env o.front hpl fun names => requireResult modName (names.mapM (cfg.helper p))
  let clos ← requireResult modName a.closures
  let pre := pre.withEntries p0 clos fun n =>
    owners[n]?.any Startup.toolchain && p.input.abi[n]?.any (!·.attrs.init)
  let pre ← if o.flags.off .consteval || o.out.dbg.isSome then pure pre else
    requireResult modName (sites.bakeInputs cfg a lib pre)
  let pre := pre.withPlatform platform
  let defined := NameSet.ofList (p0.decls.map (·.name))
  let locals := p0.decls.foldl (fun s d => if d.internal then s else s.insert d.name) ({} : NameSet)
  let lifted := leanLifts env
  let factOf (n : Name) : PassCache.NameFact :=
    let source := workers.getD n n
    let src := sources.getD source env
    let noinline := p.noinline n source ||
      (!p.input.abi.contains n && Compiler.hasNoInlineAttribute src n)
    let base := p.specializations.getD n n
    { liveFactWith src n noinline with lifted := lifted.contains base || p.liftedRoots.contains base }
  let facts := passFacts p0 pre locals factOf workers
  let localOrigins := facts.tab.filterMap fun (n, _) =>
    if owners[workers.getD n n]? == some modName then some n else none
  let facts := { facts with localOrigins := some localOrigins }
  let pre := { pre with primitiveDefs := primitiveDefinitions p facts pre }
  let mut info : Array (Name × Mid.NameInfo) := #[]
  for (n, _) in facts.tab do
    let src := sourceOf n
    if workers.contains n && (hpl.contains n || src.contains n || (src.getModuleIdxFor? n).isSome) then
      throwError "leaner: typed worker `{n}` conflicts with a Lean declaration"
    let root := workers.getD n n
    let owner := owners[root]? <|> ((src.getModuleIdxFor? root).bind (src.header.moduleNames[·]?))
    let isLocal := defined.contains n || owner.all (· == modName)
    let symbol := if p.signatures.contains n || a.entries.symbols.contains n then a.entries.symOf n else CSym.symbol src n
    let edge ← if o.edges then do
      let argFns ← withEnv src (argFns p n)
      pure (some {
        root := owner.map (·.getRoot)
        lean := src.contains n || p.input.abi[n]?.any (·.publicSig?.isSome)
        argFns
        isWrite := OneWalk.isWrite src n : Mid.EdgeInfo })
    else pure none
    info := info.push (n, { contains := src.contains n, isLocal, isLocalM := isLocal, symbol,
                            impureLocal := defined.contains n, edge })
  let hide := Pipeline.hideOf { facts, pre, lib } p0
  let joins ← joinsOf hide p0 fun n => do
    let some sig := p.signatures[n]? | return none
    let ps := sig.params.toList.filterMap fun b => if b.role == .void then none else some b.view.storage
    some <$> withEnv (sourceOf n) (joinParamFacts ps)
  let exported := facts.locals.toArray.filter fun n => p.input.abi[n]?.any (·.attrs.exportName.isSome)
  return {
    modName, mainMangle := modName.mangle "", pkgPrefix := p.input.pkgPrefix, p0, facts, pre
    info := info.qsort (fun a b => Name.quickLt a.1 b.1), tgt := o.target
    joins := joins.toArray.qsort (fun a b => Name.quickLt a.1 b.1), exported
    kept
    sums := a.sums
    abiImported := (cfg.emit.imports.keys.toArray.map (·.toString)).qsort (· < ·)
    leanRoots := locals.toArray, boxed := a.entries.boxed.toArray, monos := ← requireResult modName (p.interfaceKeys cfg a) }

private def layoutPolicy (o : Hpl.Options.Config) : Hpl.Layout.Policy :=
  if o.unbox then { flags := o.front.toLayoutPolicy } else .lean

private def Input.batchRoots (input : Input) (roots selected : Array Name) (callbacks : List Callback) : Array Name :=
  let required := NameSet.ofList (selected.toList ++ callbacks.map (·.fn))
  roots.filter fun n => required.contains n || !input.abi[n]?.any (fun a => a.attrs.isLocal && a.generated)

private def LiftedProgram.batchSources (p : LiftedProgram) (views : Array BaseViews) (o : Hpl.Options.Config)
    (plan : RuntimePlan) : CoreM LayoutSources := do
  let p := { p with internalConstants := plan.internalConstants }
  let sites ← requireResult p.input.base.moduleName p.analyzeSites
  gatherLayoutSources sites views (layoutPolicy o)

private def LayoutSources.finishBatch (layout : LayoutSources) (rt : Runtime) (plan : RuntimePlan) (roots : Array Name)
    (callbacks : List Callback) (o : Hpl.Options.Config) (lib : LibTable) (providers : ModuleImports)
    (src : SrcInfo) : CoreM (ImportResolution Batch) := do
  let p := layout.sites.program
  let views := layout.views
  let target := p.input.base.moduleName
  let some view := views.find? (·.publicEnv.mainModule == target) <|>
      views.find? (fun v => (v.privateEnv.getModuleIdx? target).isSome) <|>
      views.find? (fun v => (v.publicEnv.getModuleIdx? target).isSome)
    | throwError "leaner: no environment for typed batch `{target}`"
  let (cfg, sources) ← layout.gatherAssemblySources o.target
  let plan := rt.withDataConstants plan roots p cfg
  let (sites, cfg) ← if Std.TreeSet.beq p.internalConstants plan.internalConstants then pure (layout.sites, cfg)
    else requireResult target (LiftedProgram.analyzeImages { p with internalConstants := plan.internalConstants } cfg)
  let links ← match providers.link sites cfg (roots ++ plan.names) callbacks o.flags with
    | .ok (.ready links) => pure links
    | .ok (.needSource more) => return .needSource more
    | .error why => throwError "leaner: {why}"
  let links ← if o.front.rtHpl || o.link.closed then pure links
    else requireResult target (links.linkHost (roots ++ plan.names))
  let sites := links.sites
  let cfg := links.cfg
  let p := sites.program
  let result ← requireResult target <| sites.assemble cfg (roots ++ plan.names) fun a => do
    let a ← (← plan.finish p a cfg.emit.facts).withCallbacks p cfg.emit.facts callbacks
    return { a with program := attachSrcs src a.program }
  let assembled ← match result with
    | .ok a => pure a
    | .error rs => throwError (← renderRefused o.out.diag.1 o.out.diag.2 rs)
  if o.out.repReport || o.out.explain then
    let some ev := cfg.emit.facts.nested? | throwError "leaner: missing layout evidence for `{target}`"
    if o.out.repReport then
      for row in RepReport.replayRows ev.cx assembled.program do Hpl.Io.eline row.line
    if o.out.explain then withEnv view.publicEnv (explainUnboxed cfg.heads ev.cx ev.memo)
  let front ← gatherPassFront rt.platform sites view.publicEnv sources cfg assembled o lib
  let front := { front with pre := { front.pre with planar := links.planar } }
  let imports ← requireResult target (assembled.imports p front.pre)
  let auxiliaries := gatherAuxiliaries view.publicEnv p assembled
  return .ready { assembled, front, auxiliaries, opts := o, lib, imports, mismatches := links.mismatches }

private def withRefusals (o : Hpl.Options.Config) (act : CoreM Batch) : CoreM Batch := do
  try act catch e =>
    let some f := Fail.of? e | throw e
    throwError (← renderFailure o.out.diag f)

def LiftedProgram.gatherBatch (p : LiftedProgram) (io : Hpl.Io.Ctx) (views : Array BaseViews) (roots : Array Name)
    (o : Hpl.Options.Config) (lib : LibTable := .empty) (selected : Array Name := #[])
    (ffi : List (String × Name) := []) : CoreM Batch := withRefusals o do
  let callbacks ← gatherCallbacks p.input.base.moduleName views o
  let roots := p.input.batchRoots (roots ++ callbacks.toArray.map (·.fn)) selected callbacks
  let rt ← gatherRuntime io views o ffi
  let plan := rt.plan p.input.base.moduleName roots p.input.base.decls
  let layout ← p.batchSources views o plan
  match ← layout.finishBatch rt plan roots callbacks o lib {} ⟨{}, #[]⟩ with
  | .ready b => return b
  | .needSource _ => throwError "leaner: unexpected import request without a module interface"

private def Input.prepareBatch (input : Input) (views : Array BaseViews) (o : Hpl.Options.Config)
    (plan : RuntimePlan) (implementations : Std.HashMap Name Name) : CoreM LayoutSources := do
  let target := input.base.moduleName
  let p ← requireResult target (prepare input)
  let analyze (q : Program) := do
    let lifted ← requireResult target (q.lowerPrimitives >>= (·.lift implementations))
    lifted.batchSources views o plan
  let original ← analyze p.program
  let cx := original.ctx o.target.layout
  let table ← requireResult target (original.keys.layoutTable cx)
  let some specialized ← requireResult target (p.specialize? ⟨cx, table.memo⟩) | return original
  analyze specialized

private def withAlternatives? (target : Name) (views : Array BaseViews) (o : Hpl.Options.Config)
    (build : Array BaseViews → CSimp.Alternatives → CoreM (Except String Batch)) : CoreM (Option Batch) := do
  if o.flags.off .csimplogical || o.flags.off .fuse then return none
  let some i := views.findIdx? (·.publicEnv.mainModule == target) | return none
  let some view := views[i]? | return none
  let saved ← Core.saveState
  let result : Except String (Option Batch) ← try
    setEnv view.publicEnv
    let alts ← CSimp.alternatives view.privateEnv
    if alts.copies.isEmpty then pure (.ok none) else
      let view := { view with publicEnv := ← getEnv }
      pure ((← build (views.setIfInBounds i view) alts).map some)
  finally
    saved.restore
  match result with
  | .ok b => return b
  | .error why =>
    if o.out.explain then
      Hpl.Io.eline s!"csimp\t{target}\tkept\t{why}"
    return none

private def gatherWithRuntime (rt : Runtime) (target : Name) (views : Array BaseViews) (roots : Array Name)
    (o : Hpl.Options.Config) (lib : LibTable) (selected : Array Name) (index : Abi.Index)
    (src : SrcInfo) : CoreM Batch := do
  let callbacks ← gatherCallbacks target views o
  let roots := roots ++ callbacks.toArray.map (·.fn)
  let providers ← requireResult target (ModuleImports.plan index o.flags.level o.front)
  let assemble (views : Array BaseViews) (alts : CSimp.Alternatives) (providers : ModuleImports) :
      CoreM (Except String (ImportResolution Batch)) := do
    let copies := alts.copies.map (·.copy)
    let roots := roots ++ copies
    let requested := roots.map fun name => { name, reason := "requested batch root" : BaseRoot }
    let input ← gatherInput target views (requested ++ passRoots)
      (fun decls => (rt.plan target roots decls).requests) providers.prefer
    let mut abi := input.exportRequested views o.link.roots
    for n in alts.made do
      let some entry := abi[n]? | throwError "leaner: missing logical ABI for `{n}`"
      unless entry.attrs.isLocal && !entry.attrs.init && !entry.attrs.isExtern do
        return .error s!"cannot introduce a global or external logical helper `{n}`"
      abi := abi.insert n { entry with generated := true }
    let input := { input with abi }
    let initial := rt.plan target roots input.base.decls
    let filtered := input.batchRoots roots (selected ++ copies) callbacks
    let plan := if filtered == roots then initial else rt.plan target filtered input.base.decls
    let layout ← input.prepareBatch views o plan initial.implementations
    let p := layout.sites.program
    for l in alts.copies do
      let some original := p.signatures[l.fn]? | throwError "leaner: missing caller `{l.fn}`"
      let some copy := p.signatures[l.copy]? | throwError "leaner: missing alternate caller `{l.copy}`"
      unless original.scheme == copy.scheme && original.safe && copy.safe do
        return .error s!"incompatible logical signature for `{l.fn}`"
    for n in alts.made do
      let some sig := p.signatures[n]? | throwError "leaner: missing signature for logical helper `{n}`"
      if sig.params.isEmpty then return .error s!"logical helper `{n}` has no parameters"
    let b ← match ← layout.finishBatch rt plan filtered callbacks o lib providers src with
      | .ready b => pure b
      | .needSource more => return .ok (.needSource more)
    if alts.copies.isEmpty then return .ok (.ready b)
    let workers := p.workerOrigins
    let loops := b.front.p0.decls.filterMap fun d =>
      if alts.loops.contains (workers.getD d.name d.name) then some d.name else none
    let pairs := alts.copies.toList.map fun l => (l.fn, l.copy)
    let pre := { b.front.pre with csimpAlternatives := pairs, csimpLoops := loops.toArray }
    return .ok (.ready { b with front := { b.front with pre } })
  let build (views : Array BaseViews) (alts : CSimp.Alternatives) : CoreM (Except String Batch) := do
    let mut imports := providers
    repeat
      match ← assemble views alts imports with
      | .error why => return .error why
      | .ok (.ready b) => return .ok b
      | .ok (.needSource more) => imports := more
  if let some b ← withAlternatives? target views o build then return b
  match ← build views {} with
  | .ok b => return b
  | .error why => throwError "leaner: {why}"

def gatherBatch (io : Hpl.Io.Ctx) (target : Name) (views : Array BaseViews) (roots : Array Name)
    (o : Hpl.Options.Config) (lib : LibTable := .empty) (selected : Array Name := #[])
    (ffi : List (String × Name) := []) (index : Abi.Index := {}) (src : SrcInfo := ⟨{}, #[]⟩) : CoreM Batch := withRefusals o do
  let views ← runtimeViews io views o.front
  let rt ← gatherRuntime io views o ffi
  gatherWithRuntime rt target views roots o lib selected index src

def gatherSource (view : BaseViews) (front : Hpl.Options.FrontCfg) (selected : Array Name)
    (out : Hpl.Options.OutOpts) : CoreM Batch := do
  let env := view.publicEnv
  let roots ← localRoots env
  let front := { front with rt := false, rtHpl := false, rtAlloc := false, bignum := "" }
  let o : Hpl.Options.Config := {
    frontOptions := front.toFrontOptions, unbox := front.unbox, out
    flags := { disabled := .rtlib :: Target.knobsOff front.target.bits, target := some front.target }
    link := { runtime := .lean, alloc := .mimalloc } }
  let rt : Runtime := { cfg := front, platform := none, enabled := false, exports := {} }
  gatherWithRuntime rt env.mainModule #[view] roots o .empty selected {} ⟨{}, #[]⟩

def Batch.stage (b : Batch) (index : Abi.Index := {}) : Except Mid.Err Mid.Staged := do
  let o := b.opts
  let moduleName := b.front.modName
  unless b.front.tgt == o.target do
    throw { msg := .text s!"leaner: inconsistent C target for typed batch `{moduleName}`" }
  let flags := if o.flags.on .wfStrict then o.flags else { o.flags with exp := .wfStrict :: o.flags.exp }
  let front := { b.front with hplGlobals := index.globals.toArray.qsort (· < ·), reportAbi := flags.strict || o.out.explain }
  return { front, opts := { o with flags } }

def Batch.runPasses (b : Batch) (out : Array Mid.Out → CoreM Unit := fun _ => pure ())
    (watch : Mid.Watch CoreM := .none) : CoreM (Except Mid.Err Mid.Ran) := do
  let st ← match b.stage with
    | .ok st => pure st
    | .error e => return .error e
  let f := st.front.index
  let r ← Mid.runPasses b.lib out f st.opts watch
  return r.bind fun ran => do
    if let some fail := Target.refusal32? f.tgt ran.prog then
      throw { msg := .fail fail, checks := ran.checks }
    return ran

end Hpl.Typed
