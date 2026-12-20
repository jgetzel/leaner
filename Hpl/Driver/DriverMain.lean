module

public import Hpl.Driver.DriverProg
public import Hpl.Base.Io
public import Hpl.Back.Assemble
public import Gear.Dedup
public import Hpl.Base.Options
public import Hpl.Driver.Mid
import Hpl.Driver.PassRun
import Hpl.Base.Platform
import Hpl.Driver.Codec.Front
open Gear

public section

namespace Hpl.Driver
open Hpl.Spec.Driver Lean

structure Answer where
  exit : UInt32 := 0
  writes : Hpl.Io.Writes := #[]
  asm : Option Assemble.At := none

structure Key where
  opts : Options.Opts
  cmd : Options.Cmd
  env : Array (String × Option String)
  app : String
  compilerHash? : Option String
  cwd : String
  sysroot : String
  searchPath : SearchPath
  runtimePath : SearchPath
deriving BEq

inductive Op (T : Type) where
  | sysroot (path : Option String)
  | header (file : String)
  | imports (files : List String)
  | gather (key : Key) (again : Option (T × Mid.Skip × Array Mid.Out)) (ins : List String)
  | back (ticket : T) (ins : List String) (input : Mid.BackIn)

variable {T : Type}

@[expose] def Op.Ans : Op T → Type
  | .sysroot _ => IO.Process.Output
  | .header _ => List Name
  | .imports _ => List (List Name)
  | .gather .. => Answer ⊕ (T × Mid.Staged)
  | .back .. => Answer

def Op.name : Op T → String
  | .sysroot _ => "sysroot"
  | .header _ => "header"
  | .imports _ => "imports"
  | .gather .. => "front"
  | .back .. => "back"

theorem Op.nonempty : ∀ o : Op T, Nonempty o.Ans
  | .sysroot _ => ⟨{ exitCode := 0, stdout := "", stderr := "" }⟩
  | .header _ => ⟨[]⟩
  | .imports _ => ⟨[]⟩
  | .gather .. => ⟨.inl {}⟩
  | .back .. => ⟨{}⟩

@[expose] def effects (T : Type) : Effects := ⟨Op T, Op.Ans, Op.nonempty⟩

abbrev Drv (T : Type) := Prog (effects T)

def sysrootOf (path : Option String) : Drv T IO.Process.Output := call (E := effects T) (Op.sysroot path)
def header (f : String) : Drv T (List Name) := call (E := effects T) (Op.header f)
def imports (fs : List String) : Drv T (List (List Name)) := call (E := effects T) (Op.imports fs)
def gather (k : Key) (again : Option (T × Mid.Skip × Array Mid.Out)) (ins : List String) : Drv T (Answer ⊕ (T × Mid.Staged)) :=
  call (E := effects T) (Op.gather k again ins)
def back (t : T) (ins : List String) (bi : Mid.BackIn) : Drv T Answer :=
  call (E := effects T) (Op.back t ins bi)

private structure Observed where
  prev : String := "mid"
  outs : Array Mid.Out := #[]
  recorded : Option (Array (String × (Unit → String))) := some #[]
  pending : Option (Unit → Program × PassRun.Input) := none

private def Observed.dump (s : Observed) (path : String) : Drv T Unit := do
  let some input := s.pending | return
  let some recorded := s.recorded | return
  let (p, i) := input ()
  let outs := recorded.toList.map fun (n, val) => (n, val ())
  writeFile path (PassRun.fileText p { i with outs }).toUTF8
  print true s!"dump-input\t{i.start}\tfile={path}"

private def dumpWatch (target : Option String) : Mid.Watch (StateT Observed (Drv T)) :=
  { Mid.Watch.none with
    input := some fun name c t hide p => do
      if target.any (· != name) then return
      modify fun s => { s with pending := some fun _ => (p, { PassRun.Input.ofCfg c t hide with start := name }) }
      if target.isNone then return
      ((← get).dump (name ++ ".ir") : Drv T Unit)
      (mark "dump-input" : Drv T Unit)
      modify fun s => { s with prev := "dump-input", recorded := none, pending := none }
    output := some fun name val => modify fun s => { s with recorded := s.recorded.map (·.push (name, val)), pending := none } }

private def runMid (lib : LibTable) (opts : Options.Opts) (st : Mid.Staged) : Drv T (Except Mid.Err Mid.Mid × Observed) := do
  let timings := st.opts.out.timings
  let capture := opts.dumpInput.isSome || opts.dumpFailure.isSome
  if !timings && !capture then
    return match Mid.mid lib st.front st.opts with
      | .ok v => (.ok v, { outs := v.outs })
      | .error e => (.error e, { outs := e.outs })
  if timings then mark "mid"
  let hook (xs : Array Mid.Out) : StateT Observed (Drv T) Unit := do
    modify fun s => { s with outs := s.outs ++ xs.filter (!· matches .tick _) }
    if timings then
      for p in xs.filterMap (fun | .tick p => some p | _ => none) do
        let prev := (← get).prev
        (mark p : Drv T Unit)
        (printTimed true fun t => s!"time\t{p}\t{t p - t prev}" : Drv T Unit)
        modify fun s => { s with prev := p }
  let watch := if capture then dumpWatch opts.dumpInput else Mid.Watch.none
  (Mid.midWith lib hook st.front.index st.opts watch).run {}

private def compileCalls (lib : LibTable) (test : Option Options.DriverTest) (key : Key) (ins : List String) :
    Drv T (Option (Answer × List String)) :=
  go 10000 none
where
  go : Nat → Option (T × Mid.Skip × Array Mid.Out) → Drv T (Option (Answer × List String))
  | 0, _ => pure none
  | fuel + 1, again => do
    match ← gather key again ins with
    | .inl a => pure (some (a, []))
    | .inr (n, st) =>
      let dump := key.opts.dumpInput
      let st := if dump.isSome && !st.opts.test.passCacheCheck then { st with cache := none } else st
      let backWith (outs : Array Mid.Out) (res : Except (Mid.Msg × Option Fresh.Hide) PassCache.Value) := do
        let bi : Mid.BackIn := { outs, result := res }
        let cache := (st.cache.map fun (p, fp) => [p, fp]).getD []
        pure (some (← back n ins bi, cache))
      let ix := st.front.index
      let ask (r : PassCache.Reads) : Json := ix.answers r st.opts.out.dbg
      let keyed ← match st.cache with
        | some (p, fp) => do
          mark "passcache-key0"
          let k := st.key
          mark "passcache-key"
          if st.opts.out.timings then printTimed true fun t => s!"time\tpasscache-key\t{t "passcache-key" - t "passcache-key0"}"
          pure (some (p, k, fp))
        | none => pure none
      let withFns (st : Mid.Staged) : Drv T Mid.Staged := match st.cache with
        | some (_, fp) => do
          let b := match ← node fp with | .file b => b | _ => .empty
          pure { st with front := { st.front with fnCache := some b } }
        | none => pure st
      let hit ← match keyed with
        | some (p, k, _) => do
          let h := match ← node p with | .file e => PassCache.hitOf k e ask | _ => none
          if st.opts.out.timings then print true s!"time\tpasscache\t{if h.isSome then "hit" else "miss"}"
          pure h
        | none => pure none
      if let some v := hit then
        if !st.opts.test.passCacheCheck && !v.hasOutput then return ← backWith #[] (.ok v)
      let (r, observed) ← runMid lib key.opts (← withFns st)
      let outs := observed.outs
      let refused (e : Mid.Err) := do
        if let some path := key.opts.dumpFailure then observed.dump path
        backWith outs (.error (e.msg, e.hide))
      if let some v := hit then
        return ← match r with
          | .ok w =>
            if !st.opts.test.passCacheCheck then backWith outs (.ok w.value)
            else if w.value.same v then backWith outs (.ok v)
            else backWith outs (.error (.text s!"leaner: internal: -T pass-cache-check: the result kept in {(st.cache.map (·.1)).getD ""} differs from this run's (Hpl/Driver/PassCache.lean)", none))
          | .error e => refused e
      match r with
      | .ok v =>
        if again.isNone then
          match test, st.retry with
          | some .retry, some retry => return ← go fuel (some (n, retry.skip, outs))
          | _, _ => pure ()
        if let some (p, k, fp) := keyed then
          writeFile p (PassCache.entryOf k v.value (ask v.value.asked))
          if let some file := v.fnStore then writeFile fp file
        backWith outs (.ok v.value)
      | .error e =>
        match st.retry.bind (Mid.retryOf · e) with
        | none => refused e
        | some (s, line) =>
          let os := if st.opts.out.timings || st.opts.out.explain then outs ++ (line.map (Mid.Out.line true)).toArray else outs
          go fuel (some (n, s, os))

private def envVars : List String := ["LEAN_PATH", "LEAN_SYSROOT", "LEANER_PLATFORM_DIR", "HPL_CXX", "LEANER_STORE", "XDG_CACHE_HOME", "HOME"]

private def path (p : System.FilePath) : String := p.toString

private def leanOnPath : List System.FilePath → Drv T (Option String)
  | [] => pure none
  | d :: ds => do
    match ← realPath (path (d / "lean")) with
    | some r => pure (some r)
    | none => leanOnPath ds

private def elanInputs (cwd : System.FilePath) : Drv T Unit := do
  let home ← getEnv "HOME"
  let elanHome ← getEnv "ELAN_HOME"
  discard <| getEnv "ELAN_TOOLCHAIN"
  discard <| node (path (System.FilePath.mk (elanHome.getD ((home.getD "") ++ "/.elan")) / "settings.toml"))
  let cs := cwd.components
  for i in List.range cs.length do
    let d := "/".intercalate (cs.take (i + 1))
    discard <| node s!"{d}/lean-toolchain"
    discard <| node s!"{d}/leanpkg.toml"

private def findRoot (pkg : String) (sp : SearchPath) : Drv T (Option System.FilePath × Array System.FilePath) :=
  Hpl.Io.searchRoot (fun p => do return (← node (path p)) matches .dir)
    (fun p => do return !((← node (path p)) matches .absent)) pkg sp

private structure Roots where
  found : Std.HashMap String (Option System.FilePath) := {}
  checked : Array System.FilePath := #[]

private def resolve (sp : SearchPath) (roots : Roots) (ms : List Name) :
    Drv T (Array (Name × Option System.FilePath) × Roots) := do
  let mut roots := roots
  let mut out := #[]
  for m in ms do
    let pkg := m.getRoot.toString (escape := false)
    unless roots.found.contains pkg do
      let (r, checked) ← findRoot pkg sp
      roots := { found := roots.found.insert pkg r, checked := roots.checked ++ checked }
    let r := roots.found.getD pkg none
    out := out.push (m, r.map (modToFilePath · m "olean"))
  return (out, roots)

private def closure (sp : SearchPath) (ms : List Name) (arts : NameMap ImportArtifacts := {}) :
    Drv T (Array (Name × Option System.FilePath) × Array System.FilePath) :=
  go 100000 {} (ms.foldl (·.insert ·) {}) ms #[]
where
  go : Nat → Roots → NameSet → List Name → Array (Name × Option System.FilePath) →
      Drv T (Array (Name × Option System.FilePath) × Array System.FilePath)
  | 0, roots, _, _, acc => pure (acc, roots.checked)
  | fuel + 1, roots, seen, todo, acc => do
    if todo.isEmpty then return (acc, roots.checked)
    let (rs, roots) ← resolve sp roots todo
    let fs := rs.toList.filterMap fun (m, o) => (arts.find? m).bind (·.olean?) <|> o
    let ims := (← imports (fs.map path)).flatten
    let next := ims.foldl (fun (s, l) m => if s.contains m then (s, l) else (s.insert m, m :: l)) (seen, [])
    go fuel roots next.1 next.2.reverse (acc ++ rs)

private partial def includes (d f : System.FilePath) (seen touched : List String) : Drv T (List String × List String) := do
  let key := f.normalize.toString
  if seen.contains key then return (seen, touched)
  let mut seen := key :: seen
  let mut touched := path f :: touched
  let .file b ← node (path f) | return (seen, touched)
  for l in ((String.fromUTF8? b).getD "").splitOn "\n" do
    let t := l.trimAscii.toString
    let inc : Option String :=
      if t.startsWith "#include \"" then ((t.drop 10).toString.splitOn "\"").head?
      else if t.startsWith "#include <mimalloc" then ((t.drop 10).toString.splitOn ">").head?
      else none
    if let some n := inc then
      for c in [(f.parent.getD d) / n, d / "include" / n] do
        touched := path c :: touched
        if let .file _ ← node (path c) then
          (seen, touched) ← includes d c seen touched
          break
  return (seen, touched)

private def render (o : String) (cache : List String) (is : List (Input (effects T))) : ByteArray :=
  let stem := ((System.FilePath.mk o).withExtension "").toString ++ "."
  let line : Input (effects T) → Option String
    | .path p => if p == o || p.startsWith stem || cache.contains p then none
      else some s!"path\t{p}"
    | .env v => some s!"env\t{v}"
    | .real p => some s!"real\t{p}"
    | .call k => some s!"call\t{Op.name k}"
  (String.join ((dedup (is.filterMap line)).map (· ++ "\n"))).toUTF8

private def removeStale (o : System.FilePath) : Nat → Nat → Drv T Unit
  | 0, _ => pure ()
  | fuel + 1, k => do
    let p := path (o.withExtension s!"part{k}.c")
    match ← node p with
    | .file _ => remove p; removeStale o fuel (k + 1)
    | _ => pure ()

private def lakeArtifactHash (bytes : ByteArray) : String :=
  CText.hex16 (mixHash 1723 (hash bytes))

private def lakeHash? (file : Node) : Option String := do
  let .file b := file | none
  guard (b.size == 16)
  let h ← String.fromUTF8? b
  guard (h.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
  return h

private def compilerHash? (app : System.FilePath) (required : Bool) : Drv T (Option String) := do
  if app.toString.isEmpty then return none
  let cached := lakeHash? (← node (app.toString ++ ".hash"))
  if cached.isSome || !required then return cached
  let .file b ← node (path app) | return none
  return some (lakeArtifactHash b)

private def usage (msg : String) : Drv T UInt32 := do
  for l in Options.usage msg do print true l
  return 2

private def parsed (args : List String) : Drv T (Except UInt32 (Options.Opts × Options.Cmd)) := do
  let o ← match Options.parse args with
    | .ok o => pure o
    | .error err => return .error (← usage err)
  if let some t := o.help then
    print false (Options.help t)
    return .error 0
  if o.listPasses then
    for n in Spell.names Knob do print false n
    return .error 0
  let m ← match o.mode with
    | .ok m => pure m
    | .error err => return .error (← usage err)
  match o.cmd m with
  | .ok c => return .ok (o, c)
  | .error err => return .error (← usage err)

def drv (table : LibTable) (args : List String) : Drv T UInt32 := do
  let (o, c) ← match ← parsed args with
    | .ok r => pure r
    | .error rc => return rc
  if let some name := o.dumpInput then
    unless PassRun.listing.any (·.1 == name) do
      return ← usage s!"-Z dump-input={name}: no pass of that name; leaner pass list prints the names"
  let mut envs : Array (String × Option String) := #[]
  for v in envVars ++ (if o.checkHeaders.isEmpty then [] else ["PATH"]) do envs := envs.push (v, ← getEnv v)
  let env (v : String) : Option String := (envs.find? (·.1 == v)).bind (·.2)
  let app : System.FilePath := (← realPath "/proc/self/exe").getD ""
  let cwd := (← realPath ".").getD ""
  let mut sysroot : System.FilePath := ""
  let mut searchPath : SearchPath := []
  let mut runtimePath : SearchPath := []
  let mut ins : Array String := o.inputs
  if c.needsLean then
    match env "LEAN_SYSROOT" with
    | some r => sysroot := r
    | none =>
      let pathVar ← getEnv "PATH"
      unless envs.any (·.1 == "PATH") do envs := envs.push ("PATH", pathVar)
      let some lean ← leanOnPath (System.SearchPath.parse (pathVar.getD ""))
        | print true "leaner: no lean on PATH; set LEAN_SYSROOT to a Lean toolchain (lean --print-prefix)"; return 1
      let root := ((System.FilePath.mk lean).parent.bind (·.parent)).getD ""
      if let .dir ← node (path (root / "lib" / "lean")) then
        sysroot := root
      else
        elanInputs cwd
        let r ← sysrootOf pathVar
        if r.exitCode != 0 then
          print true s!"leaner: `lean --print-prefix` exited with code {r.exitCode}: {r.stderr}"
          return 1
        sysroot := r.stdout.trimAscii.toString
        let .dir ← node (path (sysroot / "lib" / "lean"))
          | print true s!"leaner: `lean --print-prefix` printed {sysroot}, which has no lib/lean"; return 1
    let lib := sysroot / "lib" / "lean"
    searchPath := ((env "LEAN_PATH").map System.SearchPath.parse |>.getD []) ++ [lib]
    let setup? : Option ModuleSetup ← match o.setup with
      | some f => do
        let .file b ← node f | pure none
        pure ((Json.parse ((String.fromUTF8? b).getD "") >>= fromJson? (α := ModuleSetup)).toOption)
      | none => pure none
    let src? := o.inputs.find? (·.endsWith ".lean")
    let arts := (setup?.map ModuleSetup.importArts).getD {}
    let mods := arts.toList
    for (_, a) in mods do
      let a := if setup?.any (·.isModule) then Hpl.Io.privateArtifacts a else a
      ins := ins ++ a.toArrays.flatten.map path
    let direct : List Name ← match setup?.bind (·.imports?) with
      | some is => pure (is.toList.map (·.module))
      | none => match src? with
        | some f => do
          header f
        | none => pure []
    let (cl, checked) ← closure searchPath (direct ++ mods.map Prod.fst) arts
    let own := (app.parent.bind (·.parent)).map (· / "lib" / "lean")
    let rtSp := searchPath ++ own.toList
    let (rtRoot, rtSearch) ← findRoot "HplRt" rtSp
    runtimePath := rtRoot.toList ++ rtSp
    let (rt, rtChecked) ← closure runtimePath [`HplRt]
    ins := ins ++ (checked ++ rtSearch ++ rtChecked).map path
    for (m, f) in cl do
      if let some d := o.hpli then ins := ins.push (path (modToFilePath d m "hpli"))
      if let some f := f then
        ins := ins ++ (Hpl.Io.oleanParts f).map path
        ins := ins.push (path (f.withExtension "hpli"))
    for (_, f) in rt do
      if let some f := f then ins := ins ++ (Hpl.Io.oleanParts f).map path
    ins := ins ++ #[path (lib / "libleanrt.a"),
      path ((sysroot / "bin" / "cadical").withExtension System.FilePath.exeExtension), path app]
    ins := ins ++ (Hpl.Io.toolchainArchives.map fun (f : String) => path (lib / f)).toArray
    if o.runtime == .leaner then
      let root := (Hpl.Platform.root? app).getD ""
      let pd : System.FilePath := (env "LEANER_PLATFORM_DIR").getD (path (root / Hpl.Platform.rel))
      let names := o.platform.toList ++ ["linux", "wasi"]
      for n in names do ins := ins ++ #[path (pd / s!"{n}.desc"), path (pd / s!"{n}.c")]
      ins := ins ++ #[path (pd / "hpl_plat.h"), path (pd / "mimalloc-glue.c")]
      let md := root / Hpl.Platform.mimallocRel
      let mut seen : List String := []
      let mut touched : List String := []
      for f in Hpl.Platform.allocatorSources pd md do
        (seen, touched) ← includes md f seen touched
      ins := ins ++ touched.toArray
  let compilerHash? ← match c with
    | .hpl .compile => compilerHash? app true
    | .check (.oracle _) => compilerHash? app false
    | _ => pure none
  let key : Key := { opts := o, cmd := c, env := envs, app := app.toString, compilerHash?, cwd, sysroot := sysroot.toString, searchPath, runtimePath }
  let some (a, cache) ← compileCalls table o.driverTest key ins.toList | do print true "leaner: internal: the compiler's answer is not one (Hpl/Driver/DriverMain.lean compileCalls)"; return 3
  let writes := a.writes ++ (a.asm.map fun x => x.writes.map fun (p, b) => (p, .put b)).getD #[]
  for (p, x) in writes do
    match x with
    | .put b => writeFile p b
    | .append b =>
      let old := match ← node p with | .file o => o | _ => .empty
      writeFile p (old ++ b)
  if let some x := a.asm then removeStale x.out 1000000 (x.artifact.parts.size + 1)
  if let some p := o.out then
    if !(c matches .hpl (.pass ..)) && writes.any (·.1 == p) && !p.startsWith "/dev/" then writeDeclared (path ((System.FilePath.mk p).withExtension "inputs")) (render p cache)
  return a.exit

def runArgs (lib : LibTable) {m : Type → Type} [Monad m] [DriverIO (effects T) m] (args : List String) : m UInt32 := (drv (T := T) lib args).run

end Hpl.Driver
