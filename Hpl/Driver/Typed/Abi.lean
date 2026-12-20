module

public import Hpl.Driver.Typed.Assemble
public import Hpl.Back.Abi
import Hpl.Back.Startup
import Hpl.Front.LcnfWalk
import Hpl.Front.Rep
import Hpl.Front.Typed.Primitive
import Gear.CText
import Hpl.Pass.Lower
import Hpl.Front.Import.Layout
import Hpl.Front.IR.ClosureAbi
import Gear.Graph

public section

namespace Hpl.Typed

open Lean

private def canonical : Lean.Expr → Lean.Expr
  | .app f a => .app (canonical f) (canonical a)
  | .lam _ t b _ => .lam .anonymous (canonical t) (canonical b) .default
  | .forallE _ t b _ => .forallE .anonymous (canonical t) (canonical b) .default
  | .mdata _ e => canonical e
  | e => e

private def modeKey (m : Mode) : UInt64 :=
  hash (m.unique, m.borrow, m.comps, m.fields, m.spine)

private def roleKey : Role → Nat
  | .type => 0
  | .erased => 1
  | .void => 2
  | .value => 3

private def Signature.key (s : Signature) (c : Emit.Contract) : Except String UInt64 := do
  unless s.scheme.arity == s.params.size && s.params.size == c.params.size do
    throw s!"inconsistent contract arity of `{s.name}`"
  let us := s.scheme.levelParams
  let levels := (List.range us.length).map fun i => Level.param (.num .anonymous i)
  let vars := s.params.map fun b => mkFVar b.fvarId
  let key (t : Lean.Expr) := canonical ((t.abstract vars).instantiateLevelParams us levels)
  let viewKey (v : View) := (key v.logical, key v.storage)
  let scheme := (us.length, key (← normalize s.scheme.type), s.scheme.numCtorParams, s.scheme.formal?.map key)
  let ps := (s.params.zip c.params).map fun (b, p) =>
    (roleKey b.role, viewKey b.view, b.borrow, p.borrow, p.copyable, modeKey p.mode)
  return hash (scheme, ps, viewKey s.result, modeKey c.result)

private def AbiEntry.key (a : AbiEntry) : UInt64 :=
  let abi := (a.impureSig? <|> a.publicSig?).map fun s => (s.params.map fun p => (p.type, p.borrow), s.type)
  hash (a.symbol, a.boxedSymbol, abi, a.taggedReturn, a.attrs.init, a.attrs.simpleGround)

private def platformKey (target : Target.Target) : UInt64 :=
  hash (target.triple, target.bits, target.layout, target.aggRegs, target.regBytes)

private def LiftedProgram.interfaceKey (p : LiftedProgram) (cfg : Assembly) (platform : UInt64)
    (n source : Name) (sym : String) (internal : Bool) : Except String String := do
  let keyOf (n : Name) := do
    let some s := p.signatures[n]? | throw s!"missing typed signature of `{n}`"
    let some c := cfg.emit.contracts[n]? | throw s!"missing contract of `{n}`"
    s.key c
  let some abi := p.input.abi[source]? | throw s!"missing source ABI of `{n}`"
  let key ← keyOf n
  let base ← if n == source then pure key else keyOf source
  let stamp := hash (platform, n, sym, internal, key, source, base, abi.key)
  return "typed-1-" ++ Gear.CText.hex16 stamp

def LiftedProgram.interfaceKeys (p : LiftedProgram) (cfg : Assembly) (a : Assembled) :
    Except String (Array (Name × Option String)) := do
  let platform := platformKey cfg.emit.target
  let origins := p.workerOrigins
  let mut keys := #[]
  for d in a.program.decls do
    let n := d.name
    if Lower.abiFixed d then
      keys := keys.push (n, none)
      continue
    let source := origins.getD n n
    keys := keys.push (n, some (← p.interfaceKey cfg platform n source (← a.entries.symOf n) d.internal))
  return keys.qsort fun a b => Name.quickLt a.1 b.1

structure ModuleImports where
  index : Abi.Index := {}
  offers : Std.HashMap (Name × String) Abi.Candidate := {}
  required : NameSet := {}
  level : OptLevel := .full
  front : Hpl.Options.FrontCfg := {}

def ModuleImports.plan (index : Abi.Index) (level : OptLevel) (front : Hpl.Options.FrontCfg) :
    Except String ModuleImports := do
  let mut offers := {}
  for c in index.records do
    let owner := c.worker.module
    if Startup.toolchain owner || owner.getRoot == `HplRt then continue
    match c.kind with
    | .worker => if !front.unbox then continue
    | .same => pure ()
    | .copy | .refined _ => continue
    let key := (owner, c.fn)
    if offers.contains key then throw s!"duplicate provider of `{c.fn}` in `{owner}`"
    offers := offers.insert key c
  return { index, offers, level, front }

private def firstOrder (decl : Compiler.LCNF.Decl .pure) : Bool := Id.run do
  if !decl.levelParams.isEmpty || decl.inlineAttr?.isSome then return false
  let variablePort (t : Lean.Expr) :=
    t.hasFVar || t.hasLooseBVars || Primitive.isOpaqueMajor t.consumeMData ||
      (t.find? fun e => e.isSort || e.isForall || e.isLambda).isSome
  let mut result := decl.type
  for param in decl.params do
    let .forallE _ _ body _ := result.consumeMData | return false
    if variablePort param.type then return false
    result := body
  return !variablePort result

private def ModuleImports.providerFor (imports : ModuleImports) (owner : Name) (decl : Compiler.LCNF.Decl .pure)
    (sig : Compiler.LCNF.Signature .impure) (depth : Nat) : BaseProvider := Id.run do
  let cfg := imports.front
  let limit := if !cfg.copy then some CopyLimit.disabled else
    (cfg.cloneDepth.filter (depth > ·)).map CopyLimit.depth
  let fallback := if limit.isSome then BaseProvider.lean limit else .source
  if imports.offers.isEmpty then return fallback
  let some c := imports.offers[(owner, decl.name.toString)]? | return fallback
  if cfg.unbox && (c.kind matches .same) then
    let fixed (t : Lean.Expr) := t == Compiler.LCNF.ImpureType.void || t == Compiler.LCNF.ImpureType.erased ||
      Import.isScalarImpure t
    unless fixed sig.type && sig.params.all (fixed ·.type) do return fallback
  if limit.isSome || imports.level == .o0 || decl.noinlineAttr then return .hpl limit
  let .code body := decl.value | return .hpl none
  if imports.index.foreignLayouts.contains owner then return .source
  let some max := cfg.cloneThreshold | do
    if cfg.cloneDepth.isSome || imports.required.contains decl.name || c.worker.preferSource then return .source
    if !c.worker.rmode.isDefault || c.worker.modes.any (!·.isDefault) then return .source
    return if firstOrder decl then .automatic else .source
  let nodes := Lcnf.fold (fun n _ => n + 1) 0 body
  return if nodes > max then .hpl (some (.threshold nodes max)) else .source

def ModuleImports.prefer (imports : ModuleImports) : BaseLink := fun owner decl sig depth =>
  if owner.getRoot == `HplRt || (imports.front.rtHpl && Startup.toolchain owner) then none
  else some (imports.providerFor owner decl sig depth)

private structure WorkerPort where
  name : String
  layout : Ty
  ref : String

private structure Provider where
  entry : ExtFn
  ports : List WorkerPort := []
  layouts : Hpl.Program := { decls := [] }

private def Provider.mismatches (offer : Provider) (index : Abi.Index) (w : Abi.Worker)
    (planar : Ty → Bool) : Array String := Id.run do
  let mut misses := #[]
  for p in offer.ports do
    let t := p.layout
    let ref := p.ref
    let simple := Abi.spelledInline t
    if simple && t.show == ref then continue
    let expected := Abi.layout offer.layouts [] planar t
    let rows := (index.layouts.getD ref #[]).filter (·.module == w.module)
    if !simple && Abi.layoutRef expected == ref && rows.size == 1 && rows[0]?.any (·.layout == expected) then continue
    let ours := if simple then t.show else expected.compress
    let theirs := if let #[row] := rows then row.layout.compress else ref
    misses := misses.push s!"{p.name}\t{ours}\t{theirs}"
  return misses

private def workerLayout (cfg : Assembly) (data : Ty.Datas) (ev : Nested.Evidence) (d : BaseDecl) (i : Option Nat)
    (v : View) (physical native : Ty) (ref : String) (foreign : Bool) : Ty := Id.run do
  if Abi.spelledInline native && native.show == ref then return native
  if physical.sameRep native && native.isScalar && physical.show == ref then return physical
  if d.automatic then return native
  unless physical == .obj && (native == .obj || ref == Ty.obj.show) do return native
  let image := Image.workerImage? cfg.emit.facts data
  let some localTy := image ev.cx d.decl.name i v | return native
  unless localTy.sameStorage native do return native
  if ref == Ty.obj.show then return .obj
  unless foreign && !ev.cx.pol.flags.stride do return native
  let cx := { ev.cx with pol := { ev.cx.pol with flags := { ev.cx.pol.flags with stride := true } } }
  let some (.arr elem) := image cx d.decl.name i v | return native
  unless elem.strided do return native
  return .arr elem

private def worker (w : Abi.Worker) (cfg : Assembly) (data : Ty.Datas) (d : BaseDecl)
    (sig : Signature) (e : ExtFn) (foreign : Bool) : Except String (Option Provider) := do
  let some ev := cfg.emit.facts.nested? | throw "missing layout evidence"
  let ps := sig.params.toList.zipIdx.filterMap fun (b, i) =>
    if b.role == .void then none else some (b.binderName.eraseMacroScopes.toString, some i, b.view)
  unless ps.length == w.params.length && ps.length == w.modes.length && ps.length == e.params.length do
    throw "inconsistent worker arity"
  let mut memo := ev.memo
  let mut ports := #[]
  let vs := ("result", none, sig.result) :: ps
  let refs := w.ret :: w.params.map (·.1)
  let raw := e.ret :: e.params.map (·.ty)
  for (name, i, v) in vs, ref in refs, physical in raw do
    let mut t := physical
    if v.role == .value then
      let (result, next) := Hpl.Layout.layoutOf ev.cx memo v.storage
      memo := next
      let .ok entry := result | throw s!"missing layout of {v.storage}"
      if entry.unknown then
        if d.automatic then return none
        throw s!"unknown layout of {v.storage}: {entry.why}"
      let some ty := Nested.valueLayout? ev.cx v.storage entry | throw s!"no layout of {v.storage}"
      t := workerLayout cfg data ev d i v physical ty ref foreign
    ports := ports.push { name, layout := t, ref : WorkerPort }
  let r :: args := ports.toList | throw "missing worker result"
  let adts := if ports.all (Abi.spelledInline ·.layout) then [] else memo.adts.values
  let entry := w.entry e (args.map (·.layout)) r.layout
  return some { entry, ports := ports.toList, layouts := { decls := [], adts } }

private def ModuleImports.provider (imports : ModuleImports) (p : LiftedProgram) (cfg : Assembly)
    (data : Ty.Datas) (d : BaseDecl) (c : Abi.Candidate) : Except String (Option Provider) := do
  let n := d.decl.name
  let some sig := p.signatures[n]? | throw "missing signature"
  let some abi := p.input.abi[n]? | throw "missing ABI"
  unless !abi.attrs.isLocal && !abi.attrs.isExtern && abi.publicSig?.isSome && !p.bodies.contains n do
    throw "expected an imported public function"
  let w := c.worker
  unless w.mono == (← p.interfaceKey cfg (platformKey cfg.emit.target) n n abi.symbol false) do throw "stale typed signature"
  let e ← cfg.external p (← Emit.external cfg.emit.facts sig)
  let .lean sym := e.kind | throw "expected a Lean ABI entry"
  if d.automatic then
    let some (args, result) := e.keys | throw "missing storage keys"
    unless (result :: args).all (fun k => !k.anyHead || data.phantomOnly k) do return none
  match c.kind with
  | .same =>
    unless w.sym == sym do throw "wrong exported symbol"
    unless (!w.rmode.unique || e.rmode.unique) && (w.rmode.comps.isEmpty || w.rmode.comps == e.rmode.comps) do
      throw "inconsistent exported result mode"
    return some { entry := { e with rmode := w.rmode } }
  | .worker => worker w cfg data d sig e (imports.index.foreignLayouts.contains w.module)
  | .copy | .refined _ => throw "expected the original provider"

structure ModuleLinks where
  sites : SiteAnalysis
  cfg : Assembly
  planar : List (String × Bool) := []
  mismatches : Array String := #[]

inductive ImportResolution (α : Type) where
  | ready (value : α)
  | needSource (imports : ModuleImports)

def BaseProvider.limit? : BaseProvider → Option CopyLimit
  | .source | .annotation | .automatic => none
  | .lean limit | .hpl limit => limit

private def Site.needsHost (site : Site) (cfg : Assembly) : Bool := Id.run do
  let src := site.source
  let dst := site.target
  unless site.role == .value && src.view.role == .value && dst.view.role == .value && Startup.toolchain site.owner do
    return false
  let facts := cfg.emit.facts
  if src.view != dst.view then
    return src.convention == .native && dst.convention == .native && site.cleared?.isNone &&
      Primitive.isOpaqueMajor src.view.logical.consumeMData && src.view.storage.consumeMData.isAny &&
      !Primitive.isOpaqueMajor dst.view.logical.consumeMData &&
      (facts.types.storage src.view.logical).toOption == some src.view.storage &&
      (facts.types.storage dst.view.logical).toOption == some dst.view.storage &&
      (Transport.transportView? facts src dst (site.transportOrigin? facts)).isNone
  let (port, internal, direction) ← match site.kind with
    | .argument _ call _ none =>
      if (call.nativeAt? facts dst).isSome then return false
      pure (dst, src, Transport.Direction.pack)
    | .rhs _ _ (some call) | .tail _ call =>
      if (call.nativeAt? facts src).isSome then return false
      pure (src, dst, Transport.Direction.unpack)
    | _ => return false
  let .boundary n index := port.convention | return false
  let some abi := facts.abi[n]? | return false
  unless abi.attrs.runtime && abi.attrs.cffi.isNone do return false
  let .ok b := Transport.checkBoundary facts n index port.formal | return false
  let some layout := facts.layouts[internal.view.storage]? | return false
  return !layout.isScalar && Import.ofImpure? b.impure == some .obj &&
    (facts.image? ⟨b, internal, layout, direction⟩ site.imageCall?).isNone

private def BaseDecl.publicCall (d : BaseDecl) (p : LiftedProgram) (cfg : Assembly) : Bool := Id.run do
  let n := d.decl.name
  unless Startup.toolchain d.owner && d.owner != p.input.base.moduleName && d.provider == .source &&
      !d.checkBody && !d.decl.params.isEmpty && d.initializer?.isNone && p.bodies.contains n &&
      d.publicSignature? == some d.decl.toSignature do return false
  let some abi := p.input.abi[n]? | return false
  unless abi.publicSig?.isSome && !abi.attrs.isLocal && !abi.attrs.unlikely && !abi.attrs.isExtern do return false
  let some sig := p.signatures[n]? | return false
  let .ok e := Emit.external cfg.emit.facts sig | return false
  let .ok e := cfg.external p e | return false
  return e.kind matches .lean _

def LiftedProgram.analyzeImages (p : LiftedProgram) (cfg : Assembly) (external : NameSet := {}) :
    Except String (SiteAnalysis × Assembly) := do
  let sites ← p.analyzeSites external
  let some ev := cfg.emit.facts.nested? | throw "missing layout evidence"
  let table ← (← sites.storageKeys).imageTable ev.cx (Ty.Data.index cfg.keyData)
  let facts := { table.facts with cffi := cfg.emit.facts.cffi }
  return (sites, { cfg with emit := { cfg.emit with facts } })

private def SiteAnalysis.checkedCalls (sites : SiteAnalysis) (facts : Transport.Facts) (n : Name)
    (candidates : NameSet) : Except String NameSet := do
  let mut calls : NameSet := {}
  let mut blocked : NameSet := {}
  for site in ← sites.sitesOf n do
    let call ← match site.kind with
      | .argument _ call _ none | .rhs _ _ (some call) => pure call
      | _ => continue
    let .named f _ := call.target | continue
    unless candidates.contains f do continue
    if call.form != .direct || call.tail?.isSome || call.partial?.isSome then
      blocked := blocked.insert f
      continue
    if let .rhs .. := site.kind then calls := calls.insert f
    unless (site.plan facts).isOk do blocked := blocked.insert f
  return NameSet.ofList (calls.toList.filter (!blocked.contains ·))

def ModuleLinks.linkHost (links : ModuleLinks) (roots : Array Name) : Except String ModuleLinks := do
  let sites := links.sites
  let p := sites.program
  let base := p.input.base
  let roots := NameSet.ofList (roots.toList ++ BaseDecl.startupRoots base.moduleName base.decls)
  let globals := base.decls.foldl (fun ns d => if p.importedGlobal d then ns.insert d.decl.name else ns) ({} : NameSet)
  let graph := p.dependencies.filter fun n _ => !globals.contains n
  let live := Gear.Graph.reach graph roots.toList
  let mut host := []
  for n in live do
    unless graph.contains n do continue
    if (← sites.sitesOf n).any (·.needsHost links.cfg) then host := n :: host
  if host.isEmpty then return links
  let ancestors := Gear.Graph.reachBack graph host
  let candidates := base.decls.foldl (init := ({} : NameSet)) fun ns d =>
    let n := d.decl.name
    if live.contains n && ancestors.contains n && !roots.contains n && d.publicCall p links.cfg then ns.insert n else ns
  if candidates.isEmpty then return links
  let (alt, cfg) ← p.analyzeImages links.cfg candidates
  let facts := cfg.emit.facts
  let mut required : Gear.Graph Name := {}
  for n in ancestors do
    unless live.contains n do continue
    let some deps := graph[n]? | continue
    let checked ← alt.checkedCalls facts n candidates
    required := required.insert n (deps.filter (!checked.contains ·))
  let blocked := Gear.Graph.reachBack required host
  let pinned := Gear.Graph.reach required roots.toList
  let chosen := candidates.toList.filter fun n => blocked.contains n && !pinned.contains n
  if chosen.isEmpty then return links
  let chosen := NameSet.ofList chosen
  let decls ← base.decls.mapM fun d => if chosen.contains d.decl.name then d.leanEntry else pure d
  let base := { base with decls, sccs := BaseDecl.groups decls }
  let bodies := p.bodies.filter fun n _ => !chosen.contains n
  let deps := p.dependencies.filter fun n _ => !chosen.contains n
  let program := { p.toProgram with input := { p.input with base }, bodies }
  let captured := p.captured.filter fun n _ => !chosen.contains n
  let q := LiftedProgram.group program p.liftedRoots captured deps (bodies.keys.mergeSort Name.quickLt)
  let (sites, cfg) ← LiftedProgram.analyzeImages { q with internalConstants := p.internalConstants } links.cfg
  return { links with sites, cfg }

private def SiteAnalysis.publicFallback (sites : SiteAnalysis) (cfg : Assembly) (names : NameSet) :
    Except String (SiteAnalysis × Assembly) := do
  if names.isEmpty then return (sites, cfg)
  let p := sites.program
  let decls := p.input.base.decls.map fun d =>
    if names.contains d.decl.name then { d with provider := .lean d.provider.limit? } else d
  let input := { p.input with base := { p.input.base with decls } }
  LiftedProgram.analyzeImages { p with input } cfg

def ModuleImports.link (imports : ModuleImports) (sites : SiteAnalysis) (cfg : Assembly)
    (roots : Array Name) (callbacks : List Callback) (flags : Flags) : Except String (ImportResolution ModuleLinks) := do
  let p := sites.program
  if !p.input.base.decls.any (·.linked) then return .ready { sites, cfg }
  let base := p.input.base
  let globals := base.decls.foldl (fun ns d => if p.importedGlobal d then ns.insert d.decl.name else ns) ({} : NameSet)
  let reached := Gear.Graph.reach p.dependencies (roots.toList ++ BaseDecl.startupRoots base.moduleName base.decls) globals.contains
  let linked := base.decls.foldl (fun ns d => if d.linked then ns.insert d.decl.name else ns) ({} : NameSet)
  let mut uses : Abi.Uses := {}
  let mut callers : Std.HashMap Name NameSet := {}
  for f in reached do
    unless p.bodies.contains f do continue
    for site in ← sites.sitesOf f do
      let .rhs _ _ (some call) := site.kind | continue
      let .named n scheme := call.target | continue
      unless linked.contains n do continue
      if call.partial?.isSome && (flags.off .flatclo || !flatEntryArity scheme.arity ||
          p.signatures[n]?.any (·.params.any (·.role == .void))) then continue
      uses := uses.alter n.toString fun x => some (x.getD 0 + 1)
      callers := callers.alter n fun xs => some ((xs.getD {}).insert f)
  let data := Ty.Data.index cfg.keyData
  let mut source : NameSet := {}
  let mut providers := {}
  let mut workers := {}
  let mut offers := #[]
  for d in p.input.base.decls do
    unless d.linked do continue
    let n := d.decl.name
    let some c := imports.offers[(d.owner, n.toString)]? | throw s!"missing provider for `{n}`"
    let w := c.worker
    let stale := fun why => s!"error[abi.stale] {w.file}: `{n}` in `{d.owner}`: {why}; rebuild `{d.owner}` with this hpl"
    let some offer ← (imports.provider p cfg data d c).mapError stale |
      source := source.insert n
      continue
    let pl := (imports.index.arraysOf w).foldl (fun m a => m.insert a.key a.planar) ({} : Std.HashMap String Bool)
    let misses := offer.mismatches imports.index w fun t => Abi.adopt pl t == some true
    if misses.isEmpty && (c.kind matches .worker) then
      let some abi := p.input.abi[n]? | throw (stale "missing ABI")
      unless w.sym == w.expectedSymbol n abi.symbol do throw (stale "inconsistent worker symbol")
      if !pl.isEmpty then workers := workers.insert c.fn #[w]
    if misses.isEmpty && pl.isEmpty then
      providers := providers.insert n offer.entry
      continue
    offers := offers.push (d, w, offer, misses)
  let cffi ← (cfg.emit.facts.cffi.keys.filter reached.contains).mapM fun n => do
    let some sig := p.signatures[n]? | throw s!"missing C FFI signature for `{n}`"
    Emit.external cfg.emit.facts sig
  let pinned := Import.Layout.cArrays cffi callbacks
  let soa := !flags.off .soa
  let sel : Abi.Selection := { index := imports.index, workers }
  let pl := (sel.plan uses true pinned).planar
  let planar := fun t => soa && Abi.adopt pl t == some true && (Import.Layout.planarWhy? pinned t).isNone
  let mut fallback : NameSet := {}
  let mut mismatches := #[]
  for (d, w, offer, misses) in offers do
    let n := d.decl.name
    let misses := if misses.isEmpty then offer.mismatches imports.index w planar else misses
    if misses.isEmpty then
      providers := providers.insert n offer.entry
    else if d.automatic then
      if imports.required.contains n then throw s!"expected source for `{n}`"
      source := source.insert n
    else
      fallback := fallback.insert n
      for f in callers.getD n {} do
        for msg in misses do mismatches := mismatches.push s!"abi.mismatch\t{f}\t{n}\t{msg}"
  unless source.isEmpty do return .needSource { imports with required := imports.required ++ source }
  let (sites, cfg) ← sites.publicFallback cfg fallback
  let cfg := { cfg with emit := { cfg.emit with imports := providers } }
  let planar := if soa then (pl.toArray.qsort fun a b => a.1 < b.1).toList else []
  return .ready { sites, cfg, planar, mismatches := mismatches.qsort (· < ·) }

end Hpl.Typed
