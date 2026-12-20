module

public import Hpl.Driver.Driver.Finish
public import Hpl.Driver.Mid
public import Hpl.Base.Options
public import Hpl.Front.TargetIR
import Hpl.Driver.Driver.Diag
import Hpl.Driver.Driver.Source
import Hpl.Driver.Driver.Facts
import Hpl.Driver.Driver.Stages
import Hpl.Driver.Driver.Startup
import Hpl.Driver.Driver.CScan
public import Hpl.Base.Io
import Hpl.Pass.Assume
import Hpl.Front.IRUtil
import Hpl.Front.Import.Code
import Hpl.Front.Import.Lty
import Hpl.Front.Import.Layout
import Hpl.Front.Import.Program
import Hpl.Front.IRKey
import Hpl.Driver.Driver.CSimpLogical
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

structure Pause (α : Type) where
  st : Mid.Staged
  play : Mid.Out → CoreM Unit
  back : Mid.BackIn → CoreM α

def Pause.map {α β : Type} (p : Pause α) (f : α → CoreM β) : Pause β := { p with back := fun b => do f (← p.back b) }

structure Session where
  writes : Hpl.Io.Writes
  ctx : Core.Context
  state : Core.State
  start : Mid.Skip → CoreM (Pause (UInt32 × Option Assemble.At))

inductive Outcome where
  | exit (rc : UInt32) (writes : Hpl.Io.Writes := #[])
  | session (s : Session)

structure FrontEnd where
  run : Hpl.Io.Ctx → Hpl.Io.ToolRead → LibTable → Options.Opts → Options.Cmd → IO Outcome

private structure CompileInputs where
  io : Hpl.Io.Ctx
  sel : Abi.Selection
  table : LibTable
  o : Options.Config
  hpl : String
  modName : Name
  ffiIn : Array (Array Elf.Obj × Bool)
  src : Lean.FileMap × Array Lean.Elab.InfoTree
  ffi : List (String × Name)

private structure Ctx extends CompileInputs where
  tick : String → CoreM Unit
  subst : Import.Subst
  abi : Array String := #[]
  abiMismatches : Array String := #[]
  providers : Std.HashMap String (Name × Name) := {}

def ffiSetup (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (ffiPaths : Array String) : CoreM (Array (Array Elf.Obj × Bool) × List (String × Name)) := do
  let ffiIn ← ffiInputs io toolRead ffiPaths
  let mut es : List (String × Name) := []
  unless ffiPaths.isEmpty do
    let (tcExp, _) ← exportNames
    for (os, _) in ffiIn do
      for o in os do
        for (u, _) in o.undefs do
          if let some d := tcExp[u]? then unless es.any (·.1 == u) do es := es ++ [(u, d)]
  return (ffiIn, es)

private def replayLayouts (imp : Import.Imported) (p : Program) : CoreM Unit := do
  let keys := p.types.map (·.key)
  let inputs := imp.inp.cx.layout
  let (_, facts) ← Import.Layout.repAll inputs imp.tables.facts keys
  let (_, facts) ← Import.Layout.repAll inputs facts keys.reverse
  for row in RepReport.replayRows (inputs.ctx facts) p do Hpl.Io.eline row.line

private def Ctx.importStep (cx : Ctx) : CoreM Import.Imported := do
  let tick := cx.tick
  let diag := cx.o.out.diag
  let imp ← match ← Import.importModule cx.io cx.o.front (subst := cx.subst) (sel := cx.sel) (ffi := cx.ffi) with
    | .ok p => pure p
    | .error rs => throwError (← renderRefused diag.1 diag.2 rs)
  let src ← readSrcInfo cx.src (imp.program.decls.toArray.map (·.name))
  let p0 := Assume.resolve (attachSrcs src imp.program)
  let p0 := Rep.stampProgram (let bits := cx.o.target.bits; if bits == 64 then p0 else Target.lowerLits bits p0)
  tick "import"
  if cx.o.out.repReport then replayLayouts imp p0
  return { imp with program := p0 }

def checkUnboxed (o : Options.Config) (misses : List (Name × Nat × String)) : CoreM Unit := do
  let fl := o.flags
  let diag := o.out.diag
  let unbox := o.unbox
  let misses := (misses.map fun (f, x, t) => (f, t, x)).mergeSort (fun a b => a.1.toString < b.1.toString || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2))))
  let misses := misses.foldl (fun acc m => if acc.any (fun a => a.1 == m.1 && a.2.1 == m.2.1) then acc else acc ++ [m]) []
  unless misses.isEmpty || !unbox do
    let allow := fl.allowBoxed
    let ds : List Diag := misses.map fun (f, t, x) =>
      { id := .unboxedType, fn := f, site := some s!"{f}:x_{x}", severity := if allow then .warning else .error, fix := .remove t none "@[unboxed]",
        msg := s!"`{t}` is @[unboxed], but hpl has no by-value form for it, so this value is a heap cell in Lean's layout",
        hint := some "leaner passes a structure by value when every field is a scalar, a by-value structure or sum, or an object (String, Array, Nat); not when a field's type is one hpl lays out as its own cell (List, a recursive type, a sum hpl keeps in Lean's layout: `--explain` prints `sum ... kept`), nor a structure with reference fields and no array that another module declares" }
    let lines ← renderDiags diag.1 diag.2 id ds
    if allow then lines.forM fun l => Hpl.Io.eline l
    else throwError "{"\n".intercalate lines}\nhpl: {misses.length} @[unboxed] error(s); nothing written (-Z allow-boxed: warnings instead)"

private def Ctx.explainLogs (cx : Ctx) (imp : Import.Imported) : CoreM (Ctx × Import.Imported) := do
  let explain := cx.o.out.explain
  let unbox := cx.o.unbox
  let timings := cx.o.out.timings
  if explain then for l in imp.clone.log.1 do Hpl.Io.eline l
  let kept := imp.clone.kept
  if explain then for (g, r) in kept do Hpl.Io.eline s!"kept-lib\t{g}\t{r.cls.name}\t{r.text}"
  if (timings || explain) && !kept.isEmpty then Hpl.Io.eline ((if timings then "time\t" else "") ++ Import.keptLine kept)
  let link ← Abi.link imp.inp.cx cx.sel imp.refinedBase imp.clone.abi imp.tables.layout imp.tables.facts imp.program unbox
  let imp := { imp with program := link.program, tables := { imp.tables with layout := link.layout, facts := link.facts } }
  if explain then for l in link.abi ++ link.mismatches ++ cx.sel.index.notes do Hpl.Io.eline l
  return ({ cx with abi := link.abi, abiMismatches := link.mismatches, providers := link.providers }, imp)

def needPositions (o : Options.OutOpts) : Bool :=
  o.report.isSome || o.profile.isSome || o.dbg.isSome || o.explain || o.own.isSome || o.convLoop.isSome

private def Ctx.frontOf (cx : Ctx) (imp : Import.Imported) (p0 : Program) (scope : Option (Array Name)) : CoreM Mid.Front := do
  let o := cx.o
  let fl := cx.o.flags
  let modName := cx.modName
  let table := cx.table
  let tick := cx.tick
  let dbg := cx.o.out.dbg
  let (facts, pre) ← passInputs imp p0 cx.sel fun pre => do
    if fl.off .consteval || dbg.isSome then return pre
    let pre ← bakeInputs table imp.inp p0 pre
    tick "consteval-data"
    return pre
  let pre := pre.withPlatform (← gatherPlatform cx.io o)
  gatherFront table modName imp p0 scope facts pre o cx.hpl cx.sel (needPositions o.out)

def compilePause (io : Hpl.Io.Ctx) (st : Mid.Staged) (t0 : IO.Ref Nat) (tick : String → CoreM Unit)
    (finish : Option NameSet → PassCache.Value → CoreM CompileResult) : CoreM (Pause CompileResult) := do
  let o := st.opts
  let modName := st.front.modName
  let cache := o.out.passCache.map fun d =>
    let dir := System.FilePath.mk d
    ((PassCache.path dir modName).toString, (PassCache.fnPath dir modName).toString)
  if o.out.timings && cache.isNone then Hpl.Io.eline "time\tpasscache\toff"
  let front := { st.front with
    expectFile := ← if o.out.expectWrite then pure none else o.out.expect.mapM fun ef => do
      return (ef.toString, ← try (Except.ok <$> io.readFile ef) catch _ => pure (Except.error s!"leaner: --expect: cannot read {ef}")) }
  let play := printOut tick
  return { st := { st with front, cache }, play, back := fun b => do
    t0.set (← IO.monoMsNow)
    b.outs.forM play
    tick "outs"
    match b.result with
    | .ok value => finish (front.scope.map (·.foldl (·.insert ·) {})) value
    | .error (msg, hide) => throwError (← renderMsg o.out.diag msg hide) }

private def Ctx.finish (cx : Ctx) (scope : Option NameSet) (v : PassCache.Value) : CoreM CompileResult := do
  let env ← getEnv
  let penv ← if env.header.isModule then Import.privateEnv else pure env
  checkMade env penv v.made
  let unit := moduleUnit env.mainModule v
  let plan ← match gatherStartup env penv cx.modName v unit.refs (cx.o.link.runtime == .leaner) (providers := cx.providers) with
    | .ok plan => pure plan
    | .error e => throwError e
  let link : LinkContext := {
    io := cx.io, runtimes := cx.sel.index.runtimes, o := cx.o, hpl := cx.hpl, modName := cx.modName, ffiIn := cx.ffiIn, tick := cx.tick }
  link.finish v (plan.assemble unit) scope cx.abi cx.abiMismatches

private def Ctx.settle (cx : Ctx) (imp : Import.Imported) (roots : Array Name) (t0 : IO.Ref Nat) : CoreM (Pause CompileResult) := do
  let o := cx.o
  let tick := cx.tick
  let raw := imp.program
  let sel ← if cx.sel.index.layouts.isEmpty then pure cx.sel else Import.planInterfaces imp.inp.cx cx.sel imp.refinedBase raw.decls raw.extMap raw.callbacks false true
  let cx := { cx with sel }
  checkUnboxed o (imp.tables.layout.unboxedMiss.toList.filter fun (f, _, _) => raw.declMap.contains f)
  let (cx, imp) ← cx.explainLogs imp
  let p0 := imp.program
  let scope := Report.scopeOf p0 roots
  let front ← cx.frontOf imp p0 scope
  if o.out.explain then
    let heads := front.p0.heads
    explainUnboxed heads { tgt := o.target.layout, pol := { flags := o.front.toLayoutPolicy }, decls := .ofHeads heads } imp.tables.layout.lay.toMemo
  let retry := retryTables imp.inp.hpl imp.inp.subst imp.clone.log.2
  compilePause cx.io { front, opts := o, retry := some retry } t0 tick cx.finish

def compileClock (o : Options.Config) : CoreM (IO.Ref Nat × (String → CoreM Unit)) := do
  let t0 ← IO.mkRef (← IO.monoMsNow)
  let tick (phase : String) : CoreM Unit := do
    if o.out.timings then
      let n ← IO.monoMsNow
      Hpl.Io.eline s!"time\t{phase}\t{n - (← t0.get)}"
      t0.set n
  return (t0, tick)

private def compileWith (base : CompileInputs) (roots : Array Name) (subst : Import.Subst) :
    CoreM (Except (Exception × Array Name) (Pause CompileResult)) := do
  let o := base.o
  let (t0, tick) ← compileClock o
  let cx : Ctx := { base with tick, subst }
  let imp ← cx.importStep
  try
    return .ok (← cx.settle imp roots t0)
  catch e => return .error (e, imp.clone.log.2)

private def csimpStage (o : Options.Config) : CoreM CSimp.Result := do
  if o.flags.off .csimplogical then return {}
  let t0 ← IO.monoMsNow
  let result ← CSimp.relower
  if o.out.timings then Hpl.Io.eline s!"time\tcsimp-relower\t{(← IO.monoMsNow) - t0}"
  return result

private def csimpLines (low : Array CSimpLogical.Lowered) (fails : Array (Name × String)) (skip : Array (Name × String)) : Array String :=
  let lines := (low.toList.map fun l =>
      let fs := ", ".intercalate (l.uses.toList.map (s!"`{·}`"))
      match skip.find? (·.1 == l.fn) with
      | some (_, w) => s!"csimp\t{l.fn}\tkept\t{w}"
      | none => s!"csimp\t{l.fn}\tlogical\tcalls the logical definition of {fs}, every use fused") ++
    fails.toList.map fun (h, w) => s!"csimp\t{h}\tkept\tsecond lowering failed: {w}"
  lines.toArray.qsort (· < ·)

partial def compileRetrying (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (lib : LibTable) (o : Options.Config) (hpl : String) (modName : Name) (roots : Array Name) (sel : Abi.Selection) (src : Lean.FileMap × Array Lean.Elab.InfoTree) : CoreM (Mid.Skip → CoreM (Pause CompileResult)) := do
  let csimp ← csimpStage o
  let (ffiIn, ffi) ← ffiSetup io toolRead o.link.ffi
  let sel := { sel with flat := o.unbox && !o.flags.off .flatclo }
  let base : CompileInputs := { io, sel, table := lib, o, hpl, modName, ffiIn, src, ffi }
  return fun sk => go base csimp sk
where
  go (base : CompileInputs) (csimp : CSimp.Result) (sk : Mid.Skip) : CoreM (Pause CompileResult) := do
    let explain := base.o.out.explain
    let subst := { csimp.subst with csimpSkip := sk.csimp, cloneSkip := sk.clone }
    let attempt ← try compileWith base roots subst catch e => pure (.error (e, #[]))
    match attempt with
    | .ok p =>
      return p.map fun r => do
        if explain then for l in csimpLines csimp.lowered csimp.fails sk.csimp do Hpl.Io.eline l
        return r
    | .error (e, cloned) =>
      let some f := Fail.of? e | throw e
      let some (next, line) := (retryTables (Import.hplNames (← getEnv)) subst cloned).ofFail f | throwError (← renderFailure o.out.diag f)
      if o.out.timings || o.out.explain then if let some l := line then Hpl.Io.eline l
      go base csimp next

end Hpl.Driver
