module

public import Hpl.Driver.Typed.Assemble
public import Hpl.Base.Options
import Hpl.Back.Startup
import Hpl.Driver.Driver.CScan
public import Hpl.Base.Io
public import Hpl.Base.Platform
import Hpl.Driver.Driver.Facts
import Hpl.Front.Import.Rt
import Hpl.Front.PrimSym
import Hpl.Front.Par
import Lean.Compiler.NameMangling

public section

namespace Hpl.Typed

open Lean

structure Runtime where
  cfg : Hpl.Options.FrontCfg
  platform : Option Platform.Platform
  enabled : Bool
  exports : Std.HashMap String Name
  ffi : List (String × Name) := []

structure RuntimePlan where
  roots : NameSet := {}
  hot : NameSet := {}
  main : Bool := false
  ffi : List (String × Name) := []
  internalConstants : NameSet := {}
  implementations : Std.HashMap Name Name := {}

private def hasRuntime (views : Array BaseViews) : Bool :=
  views.any fun v => (v.privateEnv.getModuleIdx? `HplRt).isSome

def runtimeViews (io : Hpl.Io.Ctx) (views : Array BaseViews) (cfg : Hpl.Options.FrontCfg) : CoreM (Array BaseViews) := do
  if hasRuntime views || (!cfg.rt && !cfg.rtHpl && cfg.bignum.isEmpty) then return views
  unless (← Import.rtOLean? io).isSome do
    if cfg.rtHpl || !cfg.bignum.isEmpty then throwError "leaner: missing HplRt for typed runtime"
    return views
  let mods := #[{ module := `HplRt : Lean.Import }]
  let pub ← io.runtime.importModules mods .exported
  let priv ← io.runtime.importModules mods .private
  return views.push ⟨Import.privateEnvExt.setState pub (some priv), priv⟩

def gatherRuntime (io : Hpl.Io.Ctx) (views : Array BaseViews) (o : Hpl.Options.Config)
    (ffi : List (String × Name) := []) : CoreM Runtime := do
  let cfg := o.front
  let enabled := hasRuntime views
  if !enabled && (cfg.rtHpl || !cfg.bignum.isEmpty) then
    throwError "leaner: missing HplRt views for typed runtime"
  let platform ← Driver.gatherPlatform io o
  let mut exports : Std.HashMap String Name := {}
  if cfg.rtHpl then
    for view in views do
      let (toolchain, _) ← withEnv view.privateEnv Driver.exportNames
      for (sym, name) in toolchain do
        if let some other := exports[sym]? then
          unless name == other do throwError "leaner: conflicting toolchain exports `{name}` and `{other}` for {sym}"
        exports := exports.insert sym name
  return { cfg, platform, enabled, exports, ffi }

private def dataPrimitive (facts : Transport.Facts) (n : Name) : Bool :=
  (Provenance.primitive? n facts.abi[n]? facts.standard[n]?).any fun row =>
    row.op matches .arr _ .mkEmpty | .arr _ .push | .arr _ .replicate | .conv ..

def LiftedProgram.dataCalls? (p : LiftedProgram) (cfg : Assembly) (body : Body)
    (privateCopy := false) : Option (List Name) := do
  let mut calls := []
  let mut todo := [body]
  while let code :: rest := todo do
    todo := rest
    match code with
    | .ret _ => continue
    | .cases _ _ _ alts none =>
      guard (privateCopy && alts.all fun (arm, _) => arm.all (·.params.isEmpty))
      todo := alts.toList.map Prod.snd ++ todo
    | .let _ v next =>
      todo := next :: todo
      match v with
      | .lit _ | .alias _ | .erased => continue
      | .proj _ _ field none =>
        guard (!privateCopy || (cfg.emit.facts.fieldAccess field matches .ok .alias))
      | .const n app cell none =>
        guard (app.extra == 0 && app.dynamic?.isNone && app.args.all (·.castFrom?.isNone))
        if cell.isSome then
          guard (!privateCopy || p.input.types.ctors[n]?.any (!·.info.isUnsafe))
        else if app.residual.arity > 0 then
          guard (app.entryResult?.isNone && p.bodies.contains n && p.signatures[n]?.any (·.safe) &&
            !cfg.casts.contains n && !p.input.abi[n]?.any (·.exportsBody))
        else if privateCopy || !dataPrimitive cfg.emit.facts n then
          guard app.entryResult?.isSome
          calls := n :: calls
      | _ => none
    | _ => none
  return calls

private def LiftedProgram.dataConstants (p : LiftedProgram) (cfg : Assembly) : NameSet := Id.run do
  let facts := cfg.emit.facts
  let mut imported : NameSet := {}
  let mut shared : NameSet := {}
  let mut candidates := []
  for d in p.input.base.decls do
    unless d.importedGlobal p.input.base.moduleName && d.initializer?.isNone &&
        d.publicSignature? == some d.decl.toSignature do continue
    let n := d.decl.name
    let some sig := p.signatures[n]? | continue
    let v := sig.result
    let .ok boundary := Transport.checkBoundary facts n none v.storage | continue
    unless boundary.access == .constRead && sig.params.isEmpty && v.role == .value do continue
    imported := imported.insert n
    let some layout := facts.layouts[v.storage]? | continue
    if p.internalConstants.contains n then continue
    if layout.isScalar || (facts.image? ⟨boundary, ⟨v, v.storage, .native⟩, layout, .unpack⟩ none).isSome then
      shared := shared.insert n
    else
      candidates := n :: candidates
  let mut graph : Gear.Graph Name := {}
  let mut seen : NameSet := {}
  let mut todo := candidates
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some sig := p.signatures[n]? | continue
    unless sig.safe && !sig.recursive && !cfg.casts.contains n do continue
    if sig.params.isEmpty && !imported.contains n then continue
    if let some abi := facts.abi[n]? then
      let a := abi.attrs
      if abi.exportsBody || a.init || a.isExtern || a.implementedBy.isSome || a.exportName.isSome || a.cffi.isSome then continue
    if shared.contains n then
      graph := graph.insert n []
      continue
    let some body := p.bodies[n]? | continue
    let some calls := p.dataCalls? cfg body | continue
    graph := graph.insert n calls
    todo := calls ++ todo
  let data := graph.greatestClosed
  return NameSet.ofList (candidates.filter data.contains)

private def Runtime.planFor (rt : Runtime) (target : Name) (roots : Array Name) (decls : Array BaseDecl)
    (copies : NameSet) : RuntimePlan := Id.run do
  let copy (d : BaseDecl) := d.initializer?.isNone &&
    (copies.contains d.decl.name || (d.publicSignature?.isNone && d.decl.safe && !d.decl.recursive))
  unless rt.enabled do
    let constants := decls.foldl (init := ({} : NameSet)) fun ns d =>
      if d.importedGlobal target && copy d then ns.insert d.decl.name else ns
    return { internalConstants := constants }
  let c := rt.cfg
  let indexed := decls.foldl (fun m d => m.insert d.decl.name d) ({} : Std.HashMap Name BaseDecl)
  let (hot, bn) := Import.bnNames c.bignum
  let hot := hot ++ if c.rtHpl then Rt.objRoots else []
  let initial := hot ++ bn
  let redirect := Prim.redirects (·.on c.rtHpl c.rt)
  let mut needs : Import.RtNeeds := if c.rt || c.rtHpl then
    { perms := c.rtPerms, tasks := c.rtTask, detach := c.rtPar } else {}
  let mut plan : RuntimePlan := { roots := .ofList initial, hot := .ofList hot }
  let mut seen : NameSet := {}
  let mut todo := roots.toList ++ BaseDecl.startupRoots target decls ++ initial
  while true do
    let n :: tail := todo | do
      let fresh := needs.names.filter (!plan.roots.contains ·)
      if fresh.isEmpty then break
      plan := { plan with roots := fresh.foldl (·.insert ·) plan.roots }
      todo := fresh
      continue
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let some d := indexed[n]? | continue
    if d.importedGlobal target then
      unless copy d || (c.rtHpl && Startup.toolchain d.owner && d.initializer?.isNone) do continue
      plan := { plan with internalConstants := plan.internalConstants.insert n }
    if c.rt || c.rtHpl then
      if (Par.spec? n).isSome then needs := { needs with par := true }
      if n == ``Array.extract then needs := { needs with perms := true }
    if c.rtHpl && n == Import.entryName && d.owner == target then
      let ns := Import.rtMainNames
      plan := { plan with roots := ns.foldl (·.insert ·) plan.roots, main := true, ffi := rt.ffi }
      let span := !c.rtAlloc && rt.platform.any fun p => !p.provides.contains "pages" && p.provides.contains "arena"
      needs := { needs with alloc := c.rtAlloc, span }
      todo := ns ++ rt.ffi.map (·.2) ++ todo
    if c.rtHpl && n == `HplRt.IO.hNew then
      let ns := Rt.Group.handle.decls
      plan := { plan with roots := ns.foldl (·.insert ·) plan.roots }
      todo := ns ++ todo
    todo := d.refs.consts.toList ++ d.refs.helpers.toList ++ d.initializer?.toList ++ todo
    let .extern data := d.decl.value | continue
    let some (.standard _ sym) := getExternEntryFor data `c | continue
    if c.rtHpl && Import.taskSyms.contains sym then needs := { needs with tasks := true }
    if c.rtHpl && Rt.Group.stdin.leanSyms.contains sym then needs := { needs with stdin := true }
    let rows := (Prim.rtRows sym).filterMap (·.decl?)
    let ns := (redirect.lookup sym).toList ++ rows
    plan := { plan with roots := ns.foldl (·.insert ·) plan.roots, hot := rows.foldl (·.insert ·) plan.hot }
    todo := ns ++ todo
    if c.rtHpl && Startup.toolchain d.owner && (Prim.bySym? sym).isNone then
      if let some impl := rt.exports[sym]? then
        plan := { plan with implementations := plan.implementations.insert n impl }
        todo := impl :: todo
  return plan

def Runtime.plan (rt : Runtime) (target : Name) (roots : Array Name) (decls : Array BaseDecl) : RuntimePlan :=
  rt.planFor target roots decls {}

def Runtime.withDataConstants (rt : Runtime) (plan : RuntimePlan) (roots : Array Name)
    (p : LiftedProgram) (cfg : Assembly) : RuntimePlan :=
  let copies := p.dataConstants cfg
  if copies.isEmpty then plan else rt.planFor p.input.base.moduleName roots p.input.base.decls copies

private def RuntimePlan.bodyRoots (plan : RuntimePlan) : NameSet :=
  plan.ffi.foldl (fun ns (_, n) => ns.insert n) plan.roots

def RuntimePlan.names (plan : RuntimePlan) : Array Name :=
  plan.bodyRoots.toList.toArray.qsort Name.quickLt

def RuntimePlan.requests (plan : RuntimePlan) : Array BaseRoot :=
  let names := plan.implementations.fold (fun ns _ impl => ns.insert impl) plan.bodyRoots
  (names.toArray.qsort Name.quickLt).map fun name => { name, reason := "runtime provider" }

def RuntimePlan.finish (plan : RuntimePlan) (p : LiftedProgram) (a : Assembled)
    (facts : Transport.Facts) : Except String Assembled := do
  let owners := p.input.base.decls.foldl (fun m d => m.insert d.decl.name d.owner) ({} : Std.HashMap Name Name)
  let origins := p.workerOrigins
  let mut seen : NameSet := {}
  let mut ds := #[]
  for d in a.program.decls do
    let n := d.name
    let source := origins.getD n n
    let root := plan.roots.contains n
    let rt := owners[source]?.any (·.getRoot == `HplRt)
    if root then
      unless rt && d.internal && d.global.isNone do throw s!"invalid runtime provider for `{n}`"
      seen := seen.insert n
    let d := if rt then
      let ccold := d.ccold || p.noinline n source
      let inline := plan.hot.contains n || p.signatures[n]?.any (·.inlineAttr? == some .inline)
      { d with entry := root, cinline := inline && !d.cold && !ccold, ccold }
    else d
    ds := ds.push d
  for n in plan.roots do
    unless seen.contains n do throw s!"missing runtime provider for `{n}`"
  let mut extra := #[]
  for (sym, n) in plan.ffi do
    let some worker := a.program.decl? n | throw s!"missing FFI worker for `{n}` at {sym}"
    unless owners[n]?.any Startup.toolchain do throw s!"expected toolchain export `{n}` at {sym}"
    extra := extra.push (← Assembly.ffiEntry facts p sym worker, "__wrap_" ++ sym)
  if plan.main then
    let some u := ds.find? (·.name == `HplRt.IO.uncaught) | throw "missing uncaught exception handler"
    unless u.params.all (·.2.lay == .obj) && u.ret.lay == .obj do throw "invalid uncaught exception ABI"
    let entry ← Import.uncaughtEntry u
    extra := extra.push (entry, entry.name.mangle p.input.pkgPrefix)
  let mut entries := a.entries
  for (entry, sym) in extra do
    if p.signatures.contains entry.name || entries.symbols.contains entry.name then
      throw s!"conflicting runtime entry `{entry.name}`"
    if entries.symbols.values.contains sym then throw s!"conflicting runtime symbol {sym}"
    entries := { entries with symbols := entries.symbols.insert entry.name sym }
    ds := ds.push entry
  return { a with entries, program := ← (a.program.withDecls ds.toList).checked }

end Hpl.Typed
