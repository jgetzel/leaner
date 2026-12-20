module

import Hpl.Driver.Driver.Imports
public import Hpl.Sem.Lib
public import Hpl.Sem.Interp
public import Hpl.Base.Options
public import Hpl.Front.Fresh
public import Hpl.Front.Import.Ty
public import Std.Do.Triple.SpecLemmas
import Hpl.Back.LeanSide
import Hpl.Check.OracleTables
import Gear.CText
import Gear.Cache
import Hpl.Driver.Driver.Stages
import Hpl.Driver.Typed.Mid
import Hpl.Driver.Driver.Diag
public import Hpl.Base.Io
import Hpl.Base.Frontend
import Hpl.Base.Fail
import Hpl.Front.LeanWf
import Hpl.Spec.Oracle
import Hpl.Spec.Lib
import Lean.Elab.Frontend
public import Hpl.Front.Shape
public import Hpl.Spec.PassCache
public import Lean.Compiler.LCNF.ToImpureType
public import Hpl.Front.Import.Program
import Hpl.Pass.Layout
import Lean.Compiler.LCNF.MonoTypes

public import Hpl.Check.OracleGen
public import Hpl.Check.OracleOpts
import Hpl.Check.OraclePlant
import Hpl.Check.OracleLcnf
import Hpl.Check.OracleCache
public import Hpl.Check.OracleVerdict
import Hpl.Check.PlaceDiag
import Hpl.Front.IR.Text
import Hpl.Driver.PassRun
import Hpl.Pass.Wf
import Lean.Compiler.LCNF.PhaseExt
open Gear

public section

open Lean Compiler.LCNF Meta

namespace Hpl.Oracle
open Interp

def dumpStages (o : Opts) (stages : Array Stage) (pfx : String) : IO Unit := do
  let mut prev : Option Program := none
  for s in stages do
    if !o.dump.isEmpty then
      if let some why := IRText.programRoundTrip s.prog then
        throw <| .userError s!"leaner: internal: the IR text of the program after {pfx ++ s.name} does not read back: {why} (report this)"
    for d in s.prog.decls do
      if o.dump.any (d.name.toString.endsWith ·) then
        let kv := [("stage", pfx ++ s.name)]
        match o.dumpForm, o.json with
        | .repr, _ => IO.println (record o.json "ir" "" d.name.toString (kv ++ [("decl", toString (repr d))]))
        | .ir, true => IO.println (record true "ir" "" d.name.toString (kv ++ [("decl", IRText.declText d)]))
        | .ir, false =>
          IO.println (record false "ir" "" d.name.toString kv)
          IO.print (IRText.declText d)
    if o.castCheck then
      IO.println (Place.castCensus (pfx ++ s.name) s.prog)
      if s.role == .placeElab then
        for l in Place.castApart (pfx ++ s.name) s.prog do IO.println l
        for l in Place.scalarUp (pfx ++ s.name) s.prog do IO.println l
        IO.println (Place.neverLets (pfx ++ s.name) s.prog)
        for l in Place.markKinds (pfx ++ s.name) s.prog do IO.println l
    if o.types then
      if let some p := prev then
        for l in Place.carried (pfx ++ s.name) p s.prog fun n => o.dump.any (n.toString.endsWith ·) do IO.println l
      for l in Place.census (pfx ++ s.name) s.prog fun n => o.dump.any (n.toString.endsWith ·) do IO.println l
    prev := some s.prog

def snapshots (io : Hpl.Io.Ctx) (arts : NameMap ImportArtifacts) (lib : LibTable) (o : Opts) :
    CoreM Snapshots := do
  phase o "import start"
  let env ← Driver.loadPrivate io (← getEnv) arts
  setEnv env
  let snaps ← IO.mkRef (#[] : Array Stage)
  let dumped ← IO.mkRef (none : Option (Program × PassRun.Input))
  let outs ← IO.mkRef (#[] : Array (String × String))
  let writeDump (name : String) (p : Program) (i : PassRun.Input) : CoreM Unit := do
    let (p, i) := if o.dump.isEmpty then (p, i) else PassRun.cut (fun n => o.dump.any (n.toString.endsWith ·)) p i
    IO.FS.writeFile s!"{name}.ir" (PassRun.fileText p i)
  let input (name : String) (c : Pipeline.Cfg) (t : Options.TestOpts) (hide : Fresh.Hide) (p : Program) : CoreM Unit := do
    unless o.dumpInput == some name && (← dumped.get).isNone do return
    let i := { PassRun.Input.ofCfg c t hide with start := name, outs := (← outs.get).toList }
    dumped.set (some (p, i))
    writeDump name p i
  let watch : Mid.Watch CoreM := {
    input := o.dumpInput.map fun _ => input
    output := o.dumpInput.map fun _ name s => outs.modify (·.push (name, s ()))
    snap := fun s => do
      if let .error why := Wf.check (!s.phase.narrowed) s.prog then
        throwError "leaner: internal: after pass {s.name}: the IR is not well formed: {why} (report this)"
      let p := plantAt o.plant s
      phase o s!"stage {s.name} decls={p.decls.length}"
      snaps.modify (·.push { s with prog := p })
      return some p }
  let out := fun (os : Array Mid.Out) => os.forM (Driver.printOut fun _ => pure ())
  let report := fun (p : Program) => phase o s!"import done decls={p.decls.length}"
  let lib? := if o.noBake then none else some lib
  let (p0, inp, r, facts, inputs, roots) ← if o.typed then do
      let views : Typed.BaseViews := ⟨env, ← Import.moduleEnv⟩
      let roots ← Typed.localRoots env
      let cfg := o.cfg
      let flags := if o.noBake then { cfg.flags with disabled := .consteval :: cfg.flags.disabled } else cfg.flags
      let batch ← Typed.gatherBatch io env.mainModule #[views] roots { cfg with flags } (lib?.getD .empty)
      let front := batch.front
      report front.p0
      let ran ← batch.runPasses out watch
      pure (front.p0, Import.ImportIn.ofEnv cfg.front env {}, ran, front.facts, front.pre, ← rootDecls o front.p0)
    else do
      let imp ← match ← Import.importModule io o.cfg.front with
        | .ok p => pure p
        | .error rs => throwError (← Driver.renderRefused (← read).fileName false rs)
      report imp.program
      let cfg : Options.Config := { flags := { disabled := o.cfg.flags.disabled.filter (· == .untyped), exp := o.cfg.flags.exp } }
      let roots ← rootDecls o imp.program
      let (ran, facts, inputs) ← Driver.stages imp cfg (roots.map (·.name)) out watch lib?
      pure (imp.program, imp.inp, ran, facts, inputs, roots)
  let ran ← match r with
    | .ok r => pure r
    | .error e => e.throw o.cfg.out.diag
  if let some n := o.dumpInput then
    let some (p, i) ← dumped.get | throwError "leaner: -Z dump-input={n}: no pass of that name ran; leaner pass list prints the names"
    writeDump n p { i with outs := (← outs.get).toList }
    IO.println (record o.json "dump-input" "" n [("file", s!"{n}.ir")])
  let stages ← snaps.get
  for r in requiredRoles do
    match stages.countP (·.role == r) with
    | 0 => throwError "oracle: no stage has the role {repr r}"
    | 1 => pure ()
    | _ => throwError "oracle: more than one stage has the role {repr r}"
  return { p0, inp, stages, facts, inputs, roots, hide := ran.checks.hide }

def oracle (io : Hpl.Io.Ctx) (arts : NameMap ImportArtifacts) (lib : LibTable) (file : String) (o : Opts) : CoreM (UInt32 × Hpl.Io.Writes) := do
  let t0 ← IO.monoMsNow
  let snaps ← snapshots io arts lib o
  let stages := snaps.stages
  let r ← reference lib o snaps
  let ci ← caseInputs o snaps r
  for (what, ss) in [("-Z dump", o.dump), ("--only", o.only)] do
    for s in ss do
      unless stages.any (·.prog.decls.any (·.name.toString.endsWith s)) do
        throwError "leaner: {what}={s}: no function of the module ends with it"
  dumpStages o stages ""
  let dir? := if o.trace then none else o.cacheDir.filter (· != "")
  if o.keyOnly then
    let parts ← keyParts io arts file o (o.code.getD 0) snaps r ci
    for (n, v) in parts do
      let shown := if n == "code" then (String.fromUTF8? v).getD (CText.hex16 (hash v)) else CText.hex16 (hash v)
      IO.println s!"oracle-key\t{n}\t{shown}{if n == "toolchain" then s!"\tgithash={Lean.githash}" else ""}"
    IO.println s!"oracle-key\tkey\t{CText.hex16 (hash (keyBytes parts))}"
    return (0, #[])
  let (some dir, some code) := (dir?, o.code) | return (← verdict lib file o t0 snaps r ci, #[])
  let dir : System.FilePath := dir
  let parts ← keyParts io arts file o code snaps r ci
  let kb := keyBytes parts
  let key := CText.hex16 (hash kb)
  let unitH := CText.hex16 (hash (file, o.typed, o.cases, o.seed, o.steps, o.json, o.plant, o.mainArgs, o.only, o.noRoots, o.threads, o.noBake))
  let unit := s!"{file}#{unitH.take 8}"
  let entF := dir / s!"{key}.entry"
  let blobs := dir / "blobs"
  if let some (refs, v) := (← Hpl.Io.readBinCache? entF).bind Cache.unpair then
    if let some k' ← unref blobs refs then
      if let some vb := Cache.hit? kb (Cache.entry k' v) then
        if let some j := (String.fromUTF8? vb).bind (Json.parse · |>.toOption) then
          if let (.ok rc, .ok commit, .ok outT) := (j.getObjValAs? Nat "rc", j.getObjValAs? String "commit", j.getObjValAs? String "out") then
            IO.print outT
            checkRecord o.checkLog s!"check-skip section=oracle unit={unit} key={key} last_ok={commit} rc={rc}"
            return (rc.toUInt32, #[])
  let lastF := dir / s!"unit-{unitH}.last"
  let reason ← if let some t ← Hpl.Io.readCache? lastF then do
      let old := (t.splitOn "\n").toArray
      pure ((parts.find? fun (n, v) => !old.contains s!"{n}\t{CText.hex16 (hash v)}").map (·.1) |>.getD "no-entry")
    else pure "new"
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  (← IO.getStdout).flush
  let out0 ← IO.setStdout (IO.FS.Stream.ofBuffer buf)
  let t1 ← IO.monoMsNow
  let rc ← try verdict lib file o t0 snaps r ci
    finally
      let _ ← IO.setStdout out0
      IO.print (String.fromUTF8! (← buf.get).data)
  checkRecord o.checkLog s!"check-run section=oracle unit={unit} secs={((← IO.monoMsNow) - t1) / 1000} reason={reason} key={key}"
  let refs ← parts.mapM fun (n, x) => do
    if x.size < 4096 then return (n.toUTF8, ByteArray.mk #['i'.toUInt8] ++ x)
    return (n.toUTF8, ByteArray.mk #['b'.toUInt8] ++ (← putBlob blobs x).toUTF8)
  let v := Json.mkObj [("rc", rc.toNat), ("commit", o.commit.getD "-"),
    ("out", String.fromUTF8! (← buf.get).data)]
  let entry := Cache.entry (Cache.parts refs) v.compress.toUTF8
  let last := String.intercalate "\n" (parts.toList.map fun (n, v) => s!"{n}\t{CText.hex16 (hash v)}") ++ "\n"
  return (rc, #[(entF.toString, .put entry), (lastF.toString, .put last.toUTF8)])

def run (io : Hpl.Io.Ctx) (lib : LibTable) (file : System.FilePath) (o : Opts) (setup? : Option System.FilePath := none) : IO (UInt32 × Hpl.Io.Writes) := do
  let setupText ← setup?.mapM io.readFile
  let setup ← setupText.mapM fun text => do
    match Json.parse text >>= fromJson? (α := ModuleSetup) with
    | .ok s => pure s
    | .error e => throw <| .userError s!"bad setup file {setup?.getD ""}: {e}"
  let o := { o with setup := setupText.getD "" }
  let arts := (setup.map ModuleSetup.importArts).getD {}
  return (← io.withFrontend? file (setup? := setup) fun _ _ => oracle io arts lib file.toString o).getD (1, #[])


end Hpl.Oracle
