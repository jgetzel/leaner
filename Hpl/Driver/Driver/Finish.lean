module

public import Hpl.Back.Assemble
public import Hpl.Driver.Mid
public import Hpl.Base.Options
public import Hpl.Front.TargetIR
import Hpl.Driver.Driver.Diag
import Hpl.Driver.Driver.Source
import Hpl.Driver.Driver.CScan
public import Hpl.Driver.Driver.Link
import Hpl.Driver.Driver.RtCheck
import Hpl.Front.CSym
import Gear.CText
import Hpl.Back.Ffi
import Hpl.Back.Rt
import Hpl.Back.RtStart
import Hpl.Back.RtGlue
import Hpl.Front.PrimSym
import Hpl.Front.Import.RtEntry
import Hpl.Back.Startup
import Hpl.Base.Io
import Hpl.Front.IRUtil
import Hpl.Front.Import.Code
import Lean.Compiler.IR.EmitUtil
import Lean.Compiler.NameMangling
import Hpl.Back.EmitC.Names
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.ModPkgExt
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

structure CompileResult where
  asm : Option Assemble.Artifact
  notes : List Unbox.Note
  hpli : String
  abi : Array String
  mismatches : Array String
  linkArgs : Option String

structure LinkContext where
  io : Hpl.Io.Ctx
  runtimes : Std.HashMap Name Abi.Runtime
  o : Options.Config
  hpl : String
  modName : Name
  ffiIn : Array (Array Elf.Obj × Bool)
  tick : String → CoreM Unit
  unsupported : Std.HashMap String Name := {}

def checkMade (env penv : Environment) (ns : Array Name) : CoreM Unit := do
  for n in ns do
    if env.contains n || (env.getModuleIdxFor? n).isSome || penv.contains n || (penv.getModuleIdxFor? n).isSome then
      throwError "leaner: internal: generated name `{n}` conflicts with a Lean declaration (Hpl/Driver/Driver/Finish.lean checkMade)"

private structure Linked where
  hplRt : Bool
  progExp : Std.HashSet String
  closedProg : Bool
  linkRoots : Array String
  otherTUs : Bool
  liveRoots : Array String
  ffiObjs : Array Elf.Obj
  ffiDefs : Std.HashSet String

private structure RtOut where
  ours : Assemble.Ours
  rt : Option Assemble.Rt
  mainPre : String
  link : C.LinkCfg
  alloc : List Live.Piece
  ffiRs : Array Rt.Rec
  wrapRs : Array Rt.Rec
  platform : String := ""
  extra : Array String
  leanAbi : Array String
  renames : List (String × String)
  linkArgs : Option String

private def symOrThrow (r : Except String String) : CoreM String := match r with
  | .ok s => pure s
  | .error e => throwError e

private def mainOf (cx : LinkContext) (v : PassCache.Value) (hpl : Option Startup.HplMain) : CoreM (List C.Top) := do
  if v.entry?.isNone then return []
  let env ← getEnv
  let some d ← getLocalImpureDecl? `main | throwError "leaner: internal: `main` has no impure declaration (Hpl/Driver/Driver/Finish.lean mainOf)"
  unless d.params.size == 1 || d.params.size == 2 do throwError "leaner: invalid main function, incorrect arity when generating code"
  let exitCode := match (env.find? `main).map (·.type.getForallBody) with
    | some (.app _ r) => r.isConstOf ``UInt32
    | _ => false
  let o := cx.o
  let m : Startup.Main := {
    entry := ← symOrThrow (CSym.symbol env `main), args := d.params.size == 2, exitCode
    init := mkModuleInitializationFunctionName cx.modName env.getModulePackage? (phases := if env.header.isModule then .runtime else .all)
    stagger := !(o.flags.off .stagger || o.link.alloc == .platform || o.link.alloc == .leaner), thp := o.link.runtime != .leaner, hpl }
  if Mid.splitProviders o true then
    return (.item (.proto { scope := .leanExport } .obj m.init [(.u8, "builtin")])) :: m.tops
  return m.tops

private def linkInputs (cx : LinkContext) (v : PassCache.Value) (ours0 : Assemble.Ours) : CoreM Linked := do
  let o := cx.o
  let fl := cx.o.flags
  let modName := cx.modName
  let ffiPaths := cx.o.link.ffi
  let ffiIn := cx.ffiIn
  unless ffiIn.size == ffiPaths.size do throwError "leaner: inconsistent FFI inputs for `{modName}`"
  let hplRt := o.link.runtime == .leaner
  let progExp := (← exportNames).2
  let closedProg := Live.closedProgram (fl.off .dead) (v.entry?.isSome)
  let env ← getEnv
  let linkRoots := o.link.roots ++ (← Import.cCallbackNames).toArray.flatMap fun (f, sym, _, _) => #[sym.toString] ++ (CSym.symbol env f).toOption.toArray
  let otherTUs := env.header.moduleNames.any fun m => !Startup.toolchain m && m != modName
  let entry : Array String := if v.entry?.isSome then ((CSym.symbol env `main).toOption).toArray else #[]
  let plain := ffiIn.foldl (fun a (os, ar) => if ar then a else os.foldl (fun a o => a ++ o.undefs.map (·.1)) a) #[]
  let liveRoots := #["main"] ++ entry ++ progExp.toArray ++ plain ++ linkRoots
  let progLive : Std.HashSet String := if ffiPaths.isEmpty && !hplRt then {} else
    Live.live { roots := liveRoots, lib := !closedProg } Live.Hdr.table #[(ours0.pieces none).toList.flatten]
  let ffiObjs ← if ffiPaths.isEmpty then pure #[] else do
    pure (Ffi.linked ffiIn ((← progExterns).fold (·.insert ·) progLive))
  let ffiDefs : Std.HashSet String := ffiObjs.foldl (fun s o => o.defs.foldl (·.insert ·) s) {}
  unless cx.unsupported.isEmpty do
    let check (sym user : String) : CoreM Unit := do
      if let some n := cx.unsupported[sym]? then
        throwError "leaner: {user} requires public Lean entry `{n}` at {sym} in `{modName}`, but no checked typed provider is available"
    for sym in o.link.roots do check sym "link root"
    for obj in ffiObjs do
      for (sym, strong) in obj.undefs do
        if strong && !ffiDefs.contains sym then check sym obj.name
  return { hplRt, progExp, closedProg, linkRoots, otherTUs, liveRoots, ffiObjs, ffiDefs }

private def openRecords (cx : LinkContext) (v : PassCache.Value) (lk : Linked) (recs inits : Array Closed.Rec) : CoreM (Array (Closed.Rec × String)) := do
  let o := cx.o
  let modName := cx.modName
  let explain := cx.o.out.explain
  let diag := cx.o.out.diag
  let hplRt := lk.hplRt
  let ffiDefs := lk.ffiDefs
  if !o.edges then return #[] else do
    let rs := recs.filter fun r => !(r.kind == "closure" && ["ffi", "program"].any (r.fields.lookup "via" == some ·) &&
      (r.fields.lookup "sym").any ffiDefs.contains)
    let inProg : Std.HashSet String := if !hplRt then {} else
      (RtStart.renameList true (v.names.contains Rt.Group.task.key)).foldl (fun s (l, _) => s.insert l) (Std.HashSet.ofArray Live.Hdr.table.inline)
    let rs := rs.filter fun r => !(r.kind == "closure" && r.fields.lookup "via" == some "runtime" && (r.fields.lookup "sym").any inProg.contains)
    let rs := rs ++ inits
    let posOf := (← readPositions (rs.map (·.fn))).position diag.1
    let ls := rs.map (renderOpen diag.1 diag.2 posOf modName)
    if explain then
      ls.forM fun l => Hpl.Io.eline l
      let c (k : String) : Json := Json.num (rs.filter (·.kind == k)).size
      Hpl.Io.eline <| if diag.2 then (Json.mkObj [("record", "closed"), ("pos", s!"{diag.1}:1"), ("n", Json.num rs.size), ("call", c "call"),
          ("closure", c "closure"), ("conv", c "conv"), ("init", c "init")]).compress
        else Closed.summaryLine rs
    if o.link.closed && !rs.isEmpty then
      throwError "{"\n".intercalate ls.toList}\nhpl: --closed: {Closed.summaryLine rs}: {rs.size} edge(s) out of hpl's code; nothing written"
    pure (rs.zip ls)

private def runtimeGlobals (rtc : RtC.Cfg) : Array String :=
  let ns := RtC.mainGlobals rtc ++ RtGlue.mainGlobals
  (Std.HashSet.ofList ns).toArray.qsort (· < ·)

private def importedRuntime (runtimes : Std.HashMap Name Abi.Runtime) (modName : Name) (modules : Array Name) (rtc : RtC.Cfg) : Array String := Id.run do
  let absent := modules.any fun m => m != modName && !Startup.toolchain m && !Import.hplOwnLib m && !runtimes.contains m
  let base := if absent then Std.HashSet.ofArray (runtimeGlobals rtc) else {}
  let needs := runtimes.fold (fun s _ rt => s.insertMany rt.needs) base
  return needs.toArray.qsort (· < ·)

private def runtimeIssues (runtimes : Std.HashMap Name Abi.Runtime) (main : Abi.Runtime) (allow : Bool) (defs : Array Live.Def)
    (alloc : String → Bool) : Array String := Id.run do
  if runtimes.isEmpty then return #[]
  let provided := globalDefinitions defs
  let mut issues := #[]
  for (m, rt) in runtimes.toArray.qsort (fun a b => a.1.lt b.1) do
    let origin := s!"leaner: error[rt.import] `{m}`"
    if rt.target != main.target then
      issues := issues.push s!"{origin} was built for {rt.target}, but main was built for {main.target}"
    if rt.name != main.name then
      unless main.name == "hpl" && allow do
        issues := issues.push s!"{origin} was built with --runtime {rt.name}, but main was built with --runtime {main.name}"
    else if main.name == "hpl" then
      if rt.platform != main.platform || rt.allocator != main.allocator then
        issues := issues.push s!"{origin} was built with --platform {rt.platform} --allocator {rt.allocator}, but main was built with --platform {main.platform} --allocator {main.allocator}"
      if !allow && !rt.closed then
        issues := issues.push s!"{origin} uses Lean's runtime under -Z allow-rt"
      for n in rt.needs do
        unless provided.contains n || alloc n do
          issues := issues.push s!"{origin} requires `{n}`, which main's runtime does not provide"
  return issues

private def rtAssemble (cx : LinkContext) (v : PassCache.Value) (ours0 : Assemble.Ours) (lk : Linked) : CoreM RtOut := do
  let o := cx.o
  let modName := cx.modName
  let explain := cx.o.out.explain
  let diag := cx.o.out.diag
  let ffiPaths := cx.o.link.ffi
  let hplRt := lk.hplRt
  let ffiObjs := lk.ffiObjs
  let hasMain := v.entry?.isSome
  let envH ← getEnv
  let imported : Std.HashSet String := v.links.foldl (fun s (x, n) => let m := CSym.stem envH envH n; if (x == m || x == m ++ "___boxed") && (envH.getModuleIdxFor? n).isSome then s.insert x else s) {}
  let leanAbi : Array String := if hplRt && !o.link.allowRt then #[] else
    ours0.leanIdents.fold (init := #[]) fun a s => if imported.contains s then a.push s else a
  if !hplRt then
    let main ← mainOf cx v none
    return { ours := { ours0 with start := ours0.start ++ main }, rt := none, mainPre := "", link := {}, alloc := [], ffiRs := #[], wrapRs := #[],
             extra := #[], leanAbi, renames := [], linkArgs := none }
  let plat ← match ← Platform.find? cx.io (o.link.platform.getD (cx.o.target.platforms.headD "linux")) with
    | .ok p => pure p
    | .error e => throwError "leaner: --platform: {e}"
  let stack := o.link.stack
  let alloc := o.link.alloc.name
  if let some g := Platform.allocatorNeeds plat alloc then
    throwError "leaner: --allocator {alloc}: the platform {plat.name} has no {g} (runtime/platform/{plat.name}.desc)"
  let threads := o.link.threads
  let forks := v.names.contains Rt.Group.par.key
  let tasks := v.names.contains Rt.Group.task.key
  unless ffiPaths.isEmpty || hasMain do
    throwError "leaner: --ffi: the module of `main` reads the program's C objects (the link's --wrap goes with its C); {modName} defines no main"
  let unc ← if hasMain then do
      let lcl ← getLocalImpureDecls
      match EmitC.symbolIn (← getEnv) (lcl.foldl (·.insert ·) {}) (v.names.foldl (·.insert ·) {}) Import.uncaughtName with
      | .ok s => pure (some s)
      | .error e => throwError e
    else pure none
  let main ← mainOf cx v (unc.map fun u => { uncaught := u, args := plat.provides.contains "args", impl := plat.impl })
  let ours := { ours0 with start := ours0.start ++ main }
  let rtc : RtC.Cfg := { main := false, chunked := false, alloc := RtC.Alloc.ofName alloc, abort := o.link.abortOnPanic, groups := plat.provides, wrapped := [] }
  let (ffiRs, wraps, wrapRs) ← ffiNeeds ffiObjs (Live.defs {} {} ((ours.pieces none).push [.tops (RtC.tops { rtc with main := unc.isSome })])) (Platform.allocProvides alloc) v.names
    (if ffiObjs.isEmpty then {} else ours.refs)
  let rtLive := Live.live { roots := lk.liveRoots, lib := !lk.closedProg } Live.Hdr.table
    #[((ours.pieces none).push [.tops (RtC.tops { rtc with main := unc.isSome })]).toList.flatten]
  let apply := hasMain || RtStart.applyRenames.any (rtLive.contains ·.1) || wraps.any (·.1.startsWith "lean_apply_")
  let rtc := { rtc with wrapped := wraps.map (·.1) }
  let pre := RtStart.pieces plat (o.link.abortOnPanic) stack alloc threads forks (apply := apply) (wrapped := wraps.map (·.1)) (tasks := tasks) (target := cx.o.target) (closed := !o.link.allowRt)
  if explain then Hpl.Io.eline s!"{diag.1}:1 rt-start {modName} platform={plat.name} groups={",".intercalate plat.provides} main={hasMain} stack={(stack.map toString).getD "-"} threads={(threads.map toString).getD "-"} forks={forks} abort-on-panic={o.link.abortOnPanic} allocator={alloc}"
  let allocText ← match ← Platform.allocatorText cx.io alloc with
    | .ok t => pure t
    | .error e => throwError "leaner: --allocator {alloc}: {e}"
  let allocC : List Live.Piece := if hasMain then [.text allocText [] Platform.allocRefs] else []
  let iface : Array String := if hasMain then importedRuntime cx.runtimes modName envH.header.moduleNames rtc else #[]
  let extra := unc.toArray ++ wraps.foldl (fun a (s, h) => (a.push s!"__wrap_{s}") ++ h.toArray) #[] ++ iface
  let link := RtStart.linkCfg plat stack alloc threads apply unc.isSome
  let mainDef := if unc.isSome then "#define HPL_RT_MAIN 1\n" else ""
  let separate := Mid.splitProviders o hasMain
  let ours := if separate then ours0 else ours
  return { ours, rt := some { pre, rtc, main := unc.isSome, launch := if separate then some (main, Import.uncaughtName) else none }, mainPre := mainDef ++ (if v.plan.isSome then "#define HPL_RT_CHUNKED 1\n" else ""), link,
           alloc := allocC ++ [.text (RtStart.wrapText wraps)], ffiRs, wrapRs, platform := plat.name, extra, leanAbi, renames := RtStart.renameList apply tasks,
           linkArgs := if ffiPaths.isEmpty then none else some (String.join (wraps.map fun (w, _) => s!"-Wl,--wrap={w}\n")) }

private def buildAssemble (cx : LinkContext) (v : PassCache.Value) (lk : Linked) (openRs : Array (Closed.Rec × String)) (rt : RtOut) :
    CoreM (Option Assemble.Artifact × String) := do
  let o := cx.o
  let fl := cx.o.flags
  let modName := cx.modName
  let tick := cx.tick
  let explain := cx.o.out.explain
  let diag := cx.o.out.diag
  let dbg := cx.o.out.dbg
  let hplRt := lk.hplRt
  let env ← getEnv
  let bignum : Option String := if o.front.bignum != "" then some (env.mainModule.mangle "") else none
  let lclSyms ← getLocalImpureDecls
  let allSeeds : Array String := (lclSyms ++ v.names).filterMap fun n => (CSym.symbol env n).toOption
  let a : Assemble.In := {
    ours := rt.ours, units := o.out.units, link := { rt.link with mainModule := v.entry?.isSome }, rt := rt.rt, mainPre := rt.mainPre, bignum, alloc := rt.alloc
    live := { roots := #["main", "hpl_link_closed"] ++ lk.progExp.toArray ++ lk.linkRoots ++ rt.leanAbi ++ lk.ffiObjs.foldl (fun a o => a ++ o.undefs.map (·.1)) #[] ++ rt.extra
              kept := allSeeds, lib := !lk.closedProg, keepHdr := !hplRt || o.link.allowRt
              abi := Rt.table.fold (fun a k _ => a.push k) #[], shared := lk.otherTUs, hide := fl.lowOpt || dbg.isSome
              early := (rt.renames ++ (bignum.map Prim.bignumRenames).getD []).toArray, late := if hplRt then RtC.renames.toArray else #[]
              env := Live.Env.ofTarget o.target } }
  let runtime : Abi.Runtime :=
    { name := if hplRt then "hpl" else "lean", target := o.target.name, platform := rt.platform,
      allocator := o.link.alloc.name, closed := false, needs := #[] }
  let alloc := Platform.allocProvides (if hplRt then o.link.alloc.name else "")
  let check := explain || hplRt
  let emit := o.out.report.isNone && o.out.own.isNone
  let assembled := if check || emit then some (Assemble.run a) else none
  let checked := if check then assembled else none
  unless v.plan.isSome do tick "dead"
  if v.entry?.isSome then
    let issues := runtimeIssues cx.runtimes runtime o.link.allowRt ((checked.map (·.defs.get)).getD #[]) alloc
    unless issues.isEmpty do
      throwError "{"\n".intercalate issues.toList}\nhpl: the imported runtime requirements of `{modName}` are unsatisfied; nothing written"
  let runtime ← match checked with
    | none => pure runtime
    | some r => do
      let providers := if v.entry?.isSome then #[] else (rt.rt.map fun rti => runtimeGlobals rti.rtc).getD #[]
      let (closed, needs) ← runtimeCheck r.defs.get v.names modName diag explain hplRt openRs (o.link.allowRt) rt.ffiRs rt.wrapRs
        providers r.live (rt.renames ++ (bignum.map Prim.bignumRenames).getD []) alloc
      tick "rt"
      pure { runtime with closed, needs }
  let hpli := Abi.header modName cx.hpl o.layoutKey runtime ++ "\n" ++ v.hpli
  return (if emit then assembled.map (·.artifact.get) else none, hpli)

def LinkContext.finish (cx : LinkContext) (v : PassCache.Value) (startup : Assemble.Ours × Array Closed.Rec)
    (scope : Option NameSet := none) (abi mismatches : Array String := #[]) : CoreM CompileResult := do
  let (ours0, inits) := startup
  let linked ← linkInputs cx v ours0
  let openRs ← openRecords cx v linked (v.openRecs.getD #[]) inits
  let rt ← rtAssemble cx v ours0 linked
  let (asm, hpli) ← buildAssemble cx v linked openRs rt
  return { asm, notes := v.notes.filter (Report.inScope scope ·.decl), hpli, abi, mismatches, linkArgs := rt.linkArgs }

end Hpl.Driver
