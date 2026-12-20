module

import Hpl.Driver.Driver.Imports
public import Hpl.Driver.Driver.Compile
public import Hpl.Back.Assemble
public import Hpl.Driver.Mid
public import Hpl.Base.Options
import Hpl.Driver.Driver.Link
import Hpl.Driver.Driver.Stages
import Hpl.Driver.Driver.Diag
import Hpl.Driver.Typed.Finish
import Gear.CText
import Hpl.Front.CSym
import Hpl.Back.HeaderCheck
import Hpl.Back.Startup
import Hpl.Base.Io
import Hpl.Base.Frontend
import Hpl.Front.Import.Code
import Hpl.Front.Import.Clone
import Hpl.Front.Import.Layout
import Leaner.Annot.Ext
import Hpl.Front.IRUtil
import Hpl.Back.Rt
import Lean.Compiler.NameMangling
import Lean.Compiler.Options
import Hpl.Front.LeanWf
import Lean.Elab.Frontend
import Gear.Dedup
import Lean.Compiler.LCNF.PhaseExt

open Leaner
open Gear (dedup)

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

private def snapLints (t : Language.SnapshotTree) (cmdStx? : Option Syntax) (acc : Array (Option Syntax × MessageLog)) :
    Array (Option Syntax × MessageLog) :=
  t.children.attach.foldl (init := acc.push (cmdStx?, t.element.diagnostics.msgLog)) fun acc ⟨child, _⟩ => snapLints child.get (child.stx? <|> cmdStx?) acc
termination_by t

private structure FrontendTrees where
  env : Environment
  src : Lean.FileMap × Array Lean.Elab.InfoTree
  writes : Hpl.Io.Writes

private def runFrontendTrees (io : Hpl.Io.Ctx) (input file : String) (modName : Name) (setup? : Option ModuleSetup) (leanOut : Option System.FilePath) :
    IO (Option FrontendTrees) := do
  let inputCtx := Parser.mkInputContext input file
  let opts := Elab.async.setIfNotSet (Lean.internal.cmdlineSnapshots.setIfNotSet {} true) true
  let cadical := io.sysroot / "bin" / "cadical" |>.withExtension System.FilePath.exeExtension
  let opts := if !opts.contains `sat.solver && (← (io.pathExists cadical)) then opts.insert `sat.solver (.ofString cadical.toString) else opts
  let setup stx := do
    if let some setup := setup? then
      liftM <| setup.dynlibs.forM Lean.loadDynlib
      let imports := setup.imports?.getD stx.imports
      if !(strictOr setup.isModule stx.isModule) then
        for i in imports do
          if i.module == `Leaner.Annot.CLayout || i.module == `Leaner.Annot.NoAlloc || i.module == `Leaner.Annot.Expect then
            liftM <| Hpl.Io.eline s!"{file}:1: warning[annot.nonmodule]: `import {i.module}` in a file that is not a `module`: the executable links Lean's compiler (about 110 MB, +70 MB resident) and initializes it at startup; make `module` the file's first line and write `public import {i.module}` (with `public section` for the declarations other files or `main` need)"
      return .ok {
        trustLevel := 0
        package? := setup.package?
        mainModuleName := setup.name
        isModule := strictOr setup.isModule stx.isModule
        imports := setup.imports?.getD stx.imports
        plugins := setup.plugins
        importArts := setup.importArts
        opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
      }
    else
      return .ok {
        imports := stx.imports
        isModule := stx.isModule
        mainModuleName := modName
        opts
        trustLevel := 0
        plugins := #[]
      }
  let snap ← Language.Lean.process setup none { inputCtx with }
  let snaps := Language.toSnapshotTree snap
  let hasErrors ← snaps.runAndReport opts false {}
  let some cmdState := Language.Lean.waitForFinalCmdState? snap | return none
  let mut env := cmdState.env
  for task in cmdState.codeQualityEntryTasks do
    env := Lean.Linter.codeQualityLogExt.modifyState env fun entries => entries ++ task.get
  if hasErrors then return none
  let trees := snaps.getAll.flatMap (match ·.infoTree? with | some t => #[t] | _ => #[])
  let mut writes := #[]
  if let some base := leanOut then
    writeModule (writeIR := !Compiler.compiler.postponeCompile.get cmdState.scopes[0]!.opts)
      (← Linter.recordLints inputCtx.fileMap env (snapLints snaps none #[])) (base.addExtension "olean")
    let (references, decls) ← (Lean.Server.findModuleRefs inputCtx.fileMap trees (localVars := false)).toLspModuleRefs
    let txt := Json.compress <| toJson
      ({ module := env.mainModule, directImports := Server.collectImports ⟨snap.stx⟩, references, decls } : Lean.Server.Ilean)
    writes := #[((base.addExtension "ilean").toString, .put txt.toUTF8)]
  return some { env, src := (inputCtx.fileMap, trees), writes }

private def headerText (file : System.FilePath) (modName : Name) (env : Environment) (cfg : Hpl.Options.FrontCfg) : IO String :=
  (do
    let inp : Import.ImportIn := { cx := Import.ImportCx.ofEnv cfg env }
    let cs ← Import.cStructs inp.cx.layout
    let es := (← Import.cFfis inp {}).1
    let cbs := (← Import.cCallbacks inp {}).1
    let guard := String.ofList (modName.toString.toList.map fun c => if c.isAlphanum then c else '_')
    let env ← getEnv
    match EmitC.cHeader cfg.target.layout file.toString guard cs es cbs (fun n => (CSym.symbol env n).toOption.getD n.toString) with
    | .ok t => pure t
    | .error e => throwError e : CoreM String).toIO' { fileName := file.toString, fileMap := default, maxHeartbeats := 0 } { env }

@[extern "hpl_own_dep_hashes"] private opaque ownDepHashes : BaseIO String

@[extern "lean_run_mod_init_core"] private opaque runModInitCore (sym : @& String) : IO Bool

private def initOwnModule (st : ModuleSetup) (hash? : Option String) : IO Unit := do
  let sym := mkModuleInitializationFunctionName st.name st.package?
  let some linked := ((← ownDepHashes).splitOn "\n").findSome? fun l => match l.splitOn " " with
      | [s, h] => if s == sym then some h else none
      | _ => none
    | return
  unless hash? == some linked do
    throw <| .userError s!"leaner: this hpl links {st.name} built from inputs with Lake hash {linked}, and --dep-hash gives {hash?.getD "none"}: its native code would run in place of the source being compiled; build hpl from this tree"
  let init := mkModuleInitializationFunctionName st.name st.package? (if st.isModule then .comptime else .all)
  let ran ← withImporting (runModInitCore init)
  Hpl.Io.enableInitializers
  unless ran do
    throw <| .userError s!"leaner: this hpl lists {st.name} as linked but has no symbol {init}"

private def tagUsed (t : Leaner.TagExt) (env : Environment) : Bool :=
  !(t.ext.getState env).isEmpty || (List.range env.header.moduleNames.size).any fun i => !(t.ext.getModuleEntries env i).isEmpty

def attrsOf (env : Environment) : List Attr :=
  (if tagUsed noAllocAttr env then [.noAlloc] else []) ++ (if tagUsed nonblockingAttr env then [.nonblocking] else []) ++
  (if env.header.moduleNames.contains `LeanerPar then [.par] else []) ++ (if env.header.moduleNames.contains `Leaner.Annot then [.unique] else []) ++ (if tagUsed unboxedAttr env || tagUsed cLayoutAttr env then [.layout] else [])

private def typedUnboxedMiss (p : Program) : List (Name × Nat × String) := Id.run do
  let expected := p.heads.foldl (fun s h =>
    if (h.unboxed || h.cAbi) && h.trivial.isNone then s.insert h.name else s) ({} : NameSet)
  if expected.isEmpty then return []
  let missing := p.types.foldl (fun s r => match r.key with
    | .app n [] [] => if expected.contains n && !(r.rep matches some (some (.struct ..))) then s.insert n else s
    | _ => s) ({} : NameSet)
  if missing.isEmpty then return []
  return p.decls.foldl (fun ms d => d.foldBinders (fun ms x t => match t.key with
    | .app n [] [] => if missing.contains n then (d.name, x, n.toString) :: ms else ms
    | _ => ms) ms) []

private def compileTyped (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (lib : LibTable) (o : Options.Config)
    (hpl : String) (hpliDir : Option System.FilePath)
    (src : Lean.FileMap × Array Lean.Elab.InfoTree) (roots : Array Name) (likes : Array String) :
    CoreM (Pause CompileResult) := do
  let env ← getEnv
  let all ← Typed.localRoots env
  let mut rs := roots
  for n in roots do
    unless all.contains n do throwError "leaner: --decl {n}: no function of this module has this name"
  for l in likes do
    let ms := all.filter (·.toString.contains l)
    if ms.isEmpty then throwError "leaner: -Z decl-like={l}: no function of this module matches (have: {all.map (·.toString)})"
    rs := rs ++ ms
  let hpl := Gear.CText.hex16 (hash ("typed-1", hpl))
  let index ← Abi.readClosure io hpl hpliDir o.layoutKey (skipForeign := !o.unbox || o.flags.level == .o0)
  if o.out.explain then for l in index.notes do Hpl.Io.eline l
  let (ffiIn, ffi) ← ffiSetup io toolRead o.link.ffi
  let (t0, tick) ← compileClock o
  let views : Typed.BaseViews := ⟨env, ← Import.moduleEnv⟩
  let src ← readSrcInfo src all
  let batch ← Typed.gatherBatch io env.mainModule #[views] all o lib rs ffi index src
  let st ← match batch.stage index with
    | .ok st => pure st
    | .error e => e.throw o.out.diag
  let p := st.front.p0
  checkUnboxed o (typedUnboxedMiss p)
  let front ← gatherReports { st.front with
    scope := Report.scopeOf p rs, hplHash := hpl } (needPositions o.out)
  tick "import"
  compilePause io { st with front } t0 tick fun scope value => do
    let b ← match batch.checked index { value } with
      | .ok b => pure b
      | .error e => e.throw o.out.diag
    b.finish io views hpl ffiIn tick scope

def run (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (lib : LibTable) (o : Hpl.Options.Opts) : IO Outcome := do
  let some h := io.compilerHash? | do
    Hpl.Io.eline s!"leaner: cannot identify compiler executable '{io.app}'"
    return .exit 1
  let hpl := Gear.CText.hex16 (hash h)
  let file : System.FilePath := o.files[0]!
  let out : System.FilePath := o.out.getD ""
  let roots := o.decls.map String.toName
  let setup? := o.setup.map System.FilePath.mk
  let likes := o.likes
  let out0 := o.outOpts
  let report := out0.report
  let explain := out0.explain
  let strict := o.strict
  let timings := out0.timings
  let hpliDir := o.hpli.map System.FilePath.mk
  let t00 ← IO.monoMsNow
  if let some m := o.mutantUnique then Hpl.Io.eline s!"leaner: uniqueness checker MUTANT '{m}' is active (test only)"
  let setup ← setup?.mapM fun f => do
    match Json.parse (← io.readFile f) >>= fromJson? (α := ModuleSetup) with
    | .ok s => pure s
    | .error e => throw <| .userError s!"bad setup file {f}: {e}"
  let (input, modName) ← io.prepareFrontend file setup
  let trees ← io.withSearchPath do
    setup.forM (initOwnModule · o.depHash)
    runFrontendTrees io input file.toString modName setup (o.leanOut.map System.FilePath.mk)
  let some { env, src, writes } := trees | return .exit 1
  let arts := (setup.map ModuleSetup.importArts).getD {}
  let env ← try
    io.checkImported env arts
    loadPrivate io env arts
  catch e =>
    Hpl.Io.eline e
    return .exit 1 writes
  if timings then Hpl.Io.eline s!"time\tfrontend\t{(← IO.monoMsNow) - t00}"
  let cf := o.config (attrsOf env)
  if let .error e := o.unused cf.unbox then
    Hpl.Io.eline s!"leaner: {e}"
    return .exit 2 writes
  let unbox := cf.unbox
  let cfg := cf.front
  let tailRun (c : CompileResult) : CoreM (UInt32 × Option Assemble.At) := do
    let { asm := a, notes, hpli, abi, mismatches, linkArgs } := c
    for n in notes do Hpl.Io.eline s!"{file}: note: {n.decl}: x_{n.site}: {n.msg}"
    if let some (_, js) := report then
      if o.onlyKinds.isEmpty || o.onlyKinds.contains "note" then for n in notes do
        IO.println <| if js then (Json.mkObj (([("record", "note"), ("file", file.toString), ("pos", n.pos), ("fn", n.decl.toString),
            ("site", s!"x_{n.site}"), ("msg", n.msg)] : List (String × Json)) ++ (n.siteId.map fun s => [("conv_site", Json.str s)]).getD [])).compress
          else s!"{n.pos} note {n.decl} x_{n.site} {n.msg}{(n.siteId.map fun s => s!" site={s}").getD ""}"
    let asm := a.map fun artifact => ({ out := out.toString, artifact, hpli, linkArgs } : Assemble.At)
    if strict && !abi.isEmpty then
      unless explain do for l in abi ++ mismatches do Hpl.Io.eline l
      let advice := if o.typed then
          " (abi.convert lists the caller, callee, type and conversion site). Keep the array out of the Lean ABI or drop --strict"
        else
          " (the abi.convert records above: caller, callee, type, why hpl made no copy of the callee); remove what the record names (-Z disable=clone), keep the value out of the other module's signature, or drop --strict"
      Hpl.Io.eline s!"leaner: --strict: {abi.size} call(s) through Lean's ABI convert a contiguous array, O(n) per call{advice}"
      return (1, asm)
    return (0, asm)
  let writes ← try
      match o.cHeader with
      | some h => pure (writes.push (h, .put (← headerText file modName env cfg).toUTF8))
      | none => pure writes
    catch e =>
      Hpl.Io.eline e
      return .exit 1 writes
  try
    let ctx : Core.Context := { fileName := file.toString, fileMap := default, maxHeartbeats := 0 }
    let (start, state) ← (do
      if o.typed then
        let p ← compileTyped io toolRead lib cf hpl hpliDir src roots likes
        return fun _ => pure p
      let mut rs := roots
      for n in roots do
        unless (← getMonoDecl? n).isSome && Import.isLocal (← getEnv) n do
          throwError "leaner: --decl {n}: no function of this module has this name"
      for l in likes do
        let ms := (← getLocalImpureDecls).filter (fun (n : Name) => n.toString.contains l && !n.toString.contains "_boxed") |>.qsort (fun (a b : Name) => a.toString < b.toString)
        if ms.isEmpty then throwError "leaner: -Z decl-like={l}: no function of this module matches (have: {(← getLocalImpureDecls).map (fun (n : Name) => n.toString)})"
        rs := rs ++ ms
      let index ← Abi.readClosure io hpl hpliDir cf.layoutKey (skipForeign := !unbox)
      let owners ← Import.moduleEnv
      let owner (n : Name) := (owners.getModuleIdxFor? n).bind (owners.header.moduleNames[·]?)
      let linked (n : Name) : Bool :=
        (owner n).any Startup.toolchain && (getSigCore? owners impureSigExt n).any (fun (sig : Signature .impure) => !sig.params.isEmpty)
      let leanEntry? := if cf.front.toolchainLayout == Options.ToolchainLayout.linkedLean then some linked else none
      let sel := { index.selection owner with leanEntry? }
      compileRetrying io toolRead lib cf hpl modName rs sel src).toIO ctx { env }
    return .session { writes, ctx, state, start := fun sk => do return (← start sk).map tailRun }
  catch e =>
    Hpl.Io.eline e
    return .exit 1 writes

def cHeader (io : Hpl.Io.Ctx) (o : Hpl.Options.Opts) (file out : System.FilePath) : IO Outcome := do
  let some (modName, env) ← io.withFrontend? file (fun modName env => return (modName, ← loadPrivate io env)) | return .exit 1
  let cf := o.config (attrsOf env)
  try
    let txt ← headerText file modName env cf.front
    return .exit 0 #[(out.toString, .put txt.toUTF8)]
  catch e =>
    Hpl.Io.eline e
    return .exit 1

def checkHeader (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (o : Hpl.Options.Opts) (file : System.FilePath) (headers : List String) (cflags : List String) (json : Bool) : IO UInt32 := do
  let some env ← io.withFrontend? file fun _ env => loadPrivate io env | return 1
  let cf := o.config (attrsOf env)
  let r ← try (do
    let inp : Import.ImportIn := { cx := Import.ImportCx.ofEnv cf.front env }
    discard (Import.cStructs inp.cx.layout)
    let es := (← Import.cFfis inp {}).1
    es.mapM fun e => do
      let .cffi sym _ args ret noLen := e.kind | throwError "leaner: internal: `{e.name}` is not @[c_ffi]"
      let (lean, rlean, rptr) := (← Import.cffiLean inp {} e.name).1
      let pos := match ← findDeclarationRanges? e.name with
        | some r => s!"{file}:{r.range.pos.line}:{r.range.pos.column}" | none => file.toString
      return ({ name := e.name.toString, pos, sym, args, noLen, ret, lean, rlean, rptr } : HeaderCheck.Decl)
    : CoreM _).toIO' { fileName := file.toString, fileMap := default, maxHeartbeats := 0 } { env }
    catch e => do Hpl.Io.eline e; return 1
  let line (d : HeaderCheck.Decl) := ((d.pos.splitOn ":").reverse[1]?.bind String.toNat?).getD 0
  let ds := r.mergeSort fun a b => line a ≤ line b
  if ds.isEmpty then
    Hpl.Io.eline s!"leaner: --check-header: {file} declares no @[c_ffi] function; nothing to check"
    return 0
  let hs ← headers.mapM fun h => do return (h, ← (io.pathExists (System.FilePath.mk h)))
  let hs ← hs.mapM fun (h, p) => do
    if p then return ((← io.realPath h).toString, p) else return (h, p)
  let (txt, checks, owner) := HeaderCheck.file cf.target.layout file.toString hs ds
  let dir ← Hpl.Io.scratchDir
  let name := "hpl-check.cpp"
  Hpl.Io.writeScratch (dir / name) txt.toUTF8
  let cxxNames := match ← io.getEnv "HPL_CXX" with
    | some c => [c]
    | none => ["c++", "g++", "clang++", "cc"]
  let cxx := (← cxxNames.findM? fun n => return (← (io.findTool toolRead n).toBaseIO).toOption.isSome).getD cxxNames.head!
  let out ← try
      let exe ← io.findTool toolRead cxx
      let v ← io.runTool toolRead exe #["--version"]
      let lim := if v.stdout.contains "clang" then "-ferror-limit=0" else "-fmax-errors=0"
      io.runTool toolRead exe (#["-std=c++17", "-fsyntax-only", lim, "-w", "-x", "c++"] ++ cflags.toArray ++ #[name]) [dir / name] (dir / "hpl-check.d") dir
    catch e => do
      Hpl.Io.removeScratchDir dir
      Hpl.Io.eline s!"leaner: --check-header: cannot run the C++ compiler `{cxx}` ({e}); put one on PATH or set HPL_CXX (without HPL_CXX hpl tries c++, g++, clang++ and cc, each as a C++ compiler; C has no way to take a parameter's type out of a function's type, so the check is C++)"
      return 2
  let diag := out.stderr ++ out.stdout
  Hpl.Io.removeScratchDir dir
  let recs ← match HeaderCheck.records name checks owner diag with
    | .ok rs => pure rs
    | .error ls => do
      Hpl.Io.eline s!"leaner: --check-header: `{cxx}` did not compile the headers as C++ (first errors below); give their include directories with --cflags \"$(pkg-config --cflags LIB)\""
      for l in ls.take 10 do Hpl.Io.eline l
      return 2
  if out.exitCode != 0 && recs.isEmpty then
    Hpl.Io.eline s!"leaner: --check-header: `{cxx}` failed (exit {out.exitCode}) without an error hpl recognises; its output:"
    Hpl.Io.eprint diag
    return 2
  for (d, i) in ds.zipIdx do
    let mine := recs.filter (·.decl == i)
    if mine.isEmpty then
      IO.println <| if json then (Json.mkObj [("record", "ffi.header"), ("pos", d.pos), ("decl", d.name), ("sym", d.sym), ("status", "ok")]).compress
        else s!"{d.pos}: ok[ffi.header] {d.name} @[c_ffi {d.sym}]"
    for r in mine do
      IO.println <| if json then (Json.mkObj [("record", "ffi.header"), ("pos", d.pos), ("decl", d.name), ("sym", d.sym), ("status", "error"), ("msg", r.msg), ("header", r.header)]).compress
        else s!"{d.pos}: error[ffi.header] {d.name} @[c_ffi {d.sym}]: {r.msg}"
  let n := (dedup (recs.map (·.decl))).length
  if n > 0 then
    Hpl.Io.eline s!"leaner: --check-header: {n} of {ds.length} @[c_ffi] declaration(s) disagree with {", ".intercalate headers} (records above); change the Lean types to the header's"
    return 1
  return 0

end Hpl.Driver
