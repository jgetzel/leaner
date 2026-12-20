import Lake
open Lake DSL System

def bootStage : Bool := get_config? stage == some "2"

def hplRel : FilePath := if bootStage then "../../.." else "."

package leaner where
  srcDir := hplRel
  testDriver := "hpltest"
  enableArtifactCache := true
  restoreAllArtifacts := true
  extraDepTargets := #[`checkedConfig]

def hplDir : FilePath := __dir__ / hplRel

def configNow : List (String × Option String) :=
  [("build", get_config? build), ("opt", get_config? opt), ("split", get_config? split), ("args", get_config? args), ("symbols", get_config? symbols),
   ("passcache", get_config? passcache), ("cc", get_config? cc), ("lto", get_config? lto), ("ld", get_config? ld), ("leanrt", get_config? leanrt),
   ("relr", get_config? relr), ("pie", get_config? pie), ("cflags", get_config? cflags), ("leanercc", get_config? leanercc),
   ("stage", get_config? stage), ("selfopt", get_config? selfopt), ("bootskip", get_config? bootskip), ("bootplain", get_config? bootplain), ("hot", get_config? hot),
   ("units", get_config? units)]

def cliOpts : List String → List (String × String)
  | "-K" :: kv :: r => (cliPair kv) ++ cliOpts r
  | a :: r => (if a.startsWith "-K" then cliPair (a.drop 2).toString else []) ++ cliOpts r
  | [] => []
where cliPair (s : String) : List (String × String) :=
  match s.splitOn "=" with
  | k :: v => [(k, "=".intercalate v)]
  | [] => []

def configCheck : FetchM Unit := do
  for (k, v) in cliOpts ((← getWorkspace).lakeArgs?.getD #[]).toList do
    if let some (_, cur) := configNow.find? (·.1 == k) then
      unless cur == some v do error s!"-K {k}={v}: this tree is configured with {k}={cur.getD "(unset)"}; Lake applies -K only together with -R"
    else if (← getWorkspace).root.baseName == `leaner then
      error s!"-K {k}={v}: leaner's lakefile reads no such key (it reads {", ".intercalate (configNow.map (·.1))})"
  if let some s := get_config? stage then
    unless s == "2" do error s!"-K stage={s}: use -K stage=2 (leaner's own modules compiled by the leaner that LEANER_EXE names)"

target checkedConfig : Unit := do
  configCheck
  return .nil

def selfCArgs : Array String :=
  match get_config? selfopt with
  | some "0" => #["-O0"]
  | some "1" => #["-O1"]
  | _ => #[]

lean_lib LeanerSimd where
  srcDir := "library"

lean_lib LeanerPar where
  srcDir := "library"

lean_lib Harness where
  srcDir := "tests"
  globs := #[.submodules `Harness]

lean_lib HplRt where
  srcDir := "runtime"

lean_exe hpltest where
  root := `Harness
  srcDir := "tests"
  needs := #[`@/HplRt, `@/LeanerPar, `@/LeanerSimd, `@/Harness]
  moreLinkObjs := #[`@/ownHashesTest]
  supportInterpreter := true
  moreLeancArgs := selfCArgs

lean_exe «hpl-fuzz» where
  root := `Fuzz
  srcDir := "tests/fuzz"

module_data leanerArgs : Option (Array String)

def givenExe : BaseIO (Option FilePath) := return ((← IO.getEnv "LEANER_EXE").filter (· != "")).map FilePath.mk

def listed (o : Option String) (m : Lean.Name) : Bool := ((o.getD "").splitOn ",").contains m.toString

def modArgs (mod : Module) : FetchM (Job (Option (Array String))) := do
  if listed (get_config? bootskip) mod.name then return .pure none
  if bootStage then return .pure (if (← givenExe).isSome && mod.name != `Hpl.Front.CatchAll then some #["--runtime", "lean"] else none)
  if ((← getWorkspace).findModuleFacetConfig? (Module.facetKind ++ `leanerArgs)).isSome then fetch (mod.facet `leanerArgs) else return .pure (some #[])

def isDev : BaseIO Bool := return get_config? build == some "dev"
def keepSyms : BaseIO Bool := return (← isDev) || (get_config? symbols).isSome
def optLevel : BaseIO Nat := do
  let o := ((get_config? opt).bind String.toNat?).getD (if (← isDev) then 0 else 3)
  return if o == 0 then 0 else if o ≤ 2 then 2 else 3
def bcMode : BaseIO Bool := return get_config? opt == some "bc"
def devArgs : BaseIO (Array String) := do
  let o ← optLevel
  return #[s!"-O{o}"] ++ (if (← isDev) then #[if o == 0 then "-g" else "-g1"] else #[]) ++ (if (← keepSyms) then #["-DHPL_SYMBOLS=1", "-frecord-gcc-switches"] else #[])
def kOpt (k : String) (v : Option String) (ok : List String) (dflt : String) : Except String String :=
  match v with
  | none => .ok dflt
  | some s => if ok.contains s then .ok s else .error s!"-K {k}={s}: use one of {", ".intercalate ok}"

def hasSub (a b : String) : Bool := (a.splitOn b).length > 1

def words (s : String) : Array String := (s.splitOn " " |>.filter (· != "")).toArray

def shq (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

structure Cc where
  dir : FilePath
  cc : String
  sysroot : FilePath
  compile : Array String
  extra : Array String
  relC : Array String
  rtC : Array String
  linkCc : String
  link : Array String
  relLd : Array String
  ident : String
  deriving Inhabited, Lean.ToJson, Lean.FromJson

instance : QueryText Cc := ⟨(·.dir.toString)⟩

def ccKey : BaseIO String := do
  let ks := [("build", get_config? build), ("cc", get_config? cc), ("lto", get_config? lto), ("leanrt", get_config? leanrt),
    ("ld", get_config? ld), ("relr", get_config? relr), ("pie", get_config? pie), ("cflags", get_config? cflags)]
  let s := ks.filterMap fun (k, v) => v.map (s!"{k}={·}")
  return if s.isEmpty then "default" else s!"k-{(hash (",".intercalate s)).toUInt32}"

def ccRun (cmd : String) (args : Array String) : JobM IO.Process.Output := do
  match ← (IO.Process.output { cmd, args, stdin := .null }).toBaseIO with
  | .ok o => return o
  | .error e => error s!"leaner toolchain: cannot run {cmd}: {e}"

def relrProbe (linkCc : String) (link : Array String) : JobM (Option String) := do
  let libc := (← ccRun linkCc #["-print-file-name=libc.so.6"]).stdout.trimAscii.toString
  unless (← ccRun "grep" #["-qa", "GLIBC_ABI_DT_RELR", libc]).exitCode == 0 do return some s!"glibc < 2.36 ({libc} defines no GLIBC_ABI_DT_RELR)"
  let d ← IO.FS.createTempDir
  IO.FS.writeFile (d / "p.c") "int main(void) { return 0; }\n"
  let why ← do
    if (← ccRun linkCc #["-c", (d / "p.c").toString, "-o", (d / "p.o").toString]).exitCode != 0 then pure (some "the probe did not compile") else
    let l ← ccRun linkCc (#[(d / "p.o").toString, "-o", (d / "p").toString] ++ link ++ #["-Wl,-z,pack-relative-relocs"])
    if l.exitCode != 0 || hasSub (l.stdout ++ l.stderr) "pack-relative-relocs" then pure (some "the linker does not take -z pack-relative-relocs") else
    if (← ccRun (d / "p").toString #[]).exitCode != 0 then pure (some "a probe linked with -z pack-relative-relocs does not run") else
    pure none
  discard <| (IO.FS.removeDirAll d).toBaseIO
  return why

def writeIfChanged (f : FilePath) (s : String) (exe := false) : IO Unit := do
  if (← IO.FS.readFile f |>.toBaseIO).toOption == some s then return
  IO.FS.createDirAll f.parent.get!
  IO.FS.writeFile f s
  if exe then IO.setAccessRights f { user := { read := true, write := true, execution := true }, group := { read := true, execution := true }, other := { read := true, execution := true } }

def stub (tool : String) (gen : FilePath) : String :=
  s!"#!/bin/sh\nexec bash {shq (hplDir / "tools" / "cc" / tool).toString} {shq (gen / "config.sh").toString} \"$@\"\n"

def resolveCc : JobM Cc := do
  let lean ← getLeanInstall
  unless lean.customCc do
    error s!"leaner toolchain: Lake's C compiler is Lean's bundled clang with its own glibc ({lean.cc}); hpl links its programs with the system C compiler: run lake in the dev shell (nix develop) or with LEAN_CC=cc"
  let ex (r : Except String String) : JobM String := match r with | .ok v => pure v | .error e => error s!"leaner toolchain: {e}"
  let cc ← ex (kOpt "cc" (get_config? cc) ["clang", "gcc"] "clang")
  let lto ← ex (kOpt "lto" (get_config? lto) ["thin", "full", "0"] (if cc == "clang" then "thin" else "0"))
  let ld ← ex (kOpt "ld" (get_config? ld) ["lld", "system"] "lld")
  let relr ← ex (kOpt "relr" (get_config? relr) ["1", "0"] "1")
  let pie ← ex (kOpt "pie" (get_config? pie) ["1", "0"] "1")
  let rtOpt := (get_config? leanrt).getD (if lto == "0" || !(← (hplDir / "runtime" / "leanrt" / "leanrt.sh").pathExists) then "off" else "on")
  unless rtOpt == "on" || rtOpt == "off" || (rtOpt : FilePath).isAbsolute do
    error s!"leaner toolchain: -K leanrt={rtOpt}: use on, off or an absolute directory"
  if lto != "0" && cc != "clang" then error s!"leaner toolchain: -K lto={lto} needs -K cc=clang (gcc does not read LLVM bitcode); add -K lto=0"
  if lto != "0" && ld != "lld" then error s!"leaner toolchain: -K lto={lto} needs -K ld=lld (the system linker does not read LLVM bitcode); add -K lto=0"
  let dev ← isDev
  let t := lean.sysroot
  let gen := (← getWorkspace).root.lakeDir / "leaner-cc" / (← ccKey)
  let linkCc := "cc"
  let lld := ld == "lld" && (← (t / "bin" / "ld.lld").pathExists)
  let link := (if lld then #["-fuse-ld=lld", s!"-B{gen / "ld"}"] else #[]) ++ #[s!"-L{t / "lib"}"]
  writeIfChanged (gen / "ld" / "ld.lld") s!"#!/bin/sh\nexec bash {shq (hplDir / "tools" / "cc" / "ld.lld").toString} {shq (t / "bin" / "ld.lld").toString} \"$@\"\n" (exe := true)
  let sys ← do
    let o ← IO.Process.output { cmd := linkCc, args := #["-E", "-v", "-x", "c", "-"], stdin := .null }
    let ls := (o.stdout ++ o.stderr).splitOn "\n"
    let inc := (ls.dropWhile (!·.startsWith "#include <...>")).takeWhile (!·.startsWith "End")
    pure (inc.filter (fun l => l.startsWith " /" && hasSub l "glibc") |>.toArray.flatMap fun l => #["-isystem", l.trimAscii.toString])
  let clangCompile := #[(t / "bin" / "clang").toString, "-isystem", (t / "include" / "clang").toString] ++ sys
  let compile := if cc == "clang" then clangCompile else #["gcc"]
  let extra := words ((get_config? cflags).getD "")
  let mut relC := #[]
  let mut rtC := #[]
  let mut relLd := #[]
  let mut relOnly := #[]
  let mut leanrt := ""
  let mut ltoLd := #[]
  if !dev then
    if lto != "0" then
      relC := relC.push s!"-flto={lto}"
      let cores := (← ccRun "nproc" #[]).stdout.trimAscii.toString
      ltoLd := #["-Wl,--lto-O3", s!"-Wl,--thinlto-jobs={cores}"]
    leanrt ← match rtOpt with
      | "off" => pure ""
      | "on" =>
        let o ← ccRun (hplDir / "runtime" / "leanrt" / "leanrt.sh").toString (#["--dir"] ++ (if lto == "0" then #[] else #["--lto", lto]))
        unless o.exitCode == 0 do error s!"leaner toolchain: runtime/leanrt/leanrt.sh failed ({o.exitCode}):\n{o.stderr}"
        pure o.stdout.trimAscii.toString
      | d => pure d
    unless leanrt.isEmpty do
      rtC := #[s!"-DHPL_LEANRT={(FilePath.mk leanrt).fileName.getD leanrt}", "-frecord-gcc-switches"]
      relLd := relLd.push s!"-L{leanrt}"
    if lld then relOnly := relOnly.push "-Wl,--icf=safe"
    if relr == "1" then
      match ← relrProbe linkCc link with
      | none => relOnly := relOnly.push "-Wl,-z,pack-relative-relocs"
      | some why => logWarning s!"leaner: RELR off: {why}; release binaries are ~67 kB larger (-K relr=0: off without this note)"
    if pie == "0" then
      relC := relC.push "-fno-pie"
      relOnly := relOnly.push "-no-pie"
    relLd := relLd ++ ltoLd ++ relOnly
  let v ← ccRun compile[0]! #["--version"]
  let ident := "\n".intercalate [" ".intercalate (compile ++ extra ++ relC ++ rtC).toList, v.stdout ++ v.stderr]
  let leancCflags := words (← ccRun lean.leanc.toString #["--print-cflags"]).stdout.trimAscii.toString
  let leanLd (pre : Array String) : JobM (Array String) := do
    let w := words (← ccRun lean.leanc.toString (pre.push "--print-ldflags")).stdout.trimAscii.toString
    unless w.extract 0 leancCflags.size == leancCflags do error s!"leaner toolchain: {lean.leanc} --print-ldflags does not start with its --print-cflags"
    return w.extract leancCflags.size w.size
  let leanLdExe ← leanLd #[]
  let leanLdShared ← leanLd #["-shared"]
  let arr (xs : Array String) : String := "(" ++ " ".intercalate (xs.map shq).toList ++ ")"
  let conf := String.join [
    s!"cc={cc}\nlto={lto}\nld={ld}\nbuild={if dev then "dev" else "release"}\n",
    s!"T={shq t.toString}\nleanrt={shq leanrt}\nleanc_real={shq lean.leanc.toString}\nlink_cc={shq linkCc}\nself={shq gen.toString}\n",
    s!"compile={arr compile}\nclang_compile={arr clangCompile}\nextra={arr extra}\nrel_cflags={arr relC}\nleanc_cflags={arr leancCflags}\n",
    s!"link={arr link}\nlto_ld={arr ltoLd}\nrel_ld={arr relOnly}\n",
    s!"ar={shq lean.ar.toString}\nlean_ld={arr leanLdExe}\nlean_ld_shared={arr leanLdShared}\n"]
  writeIfChanged (gen / "config.sh") conf
  writeIfChanged (gen / "bin" / "leanc") (stub "leanc" gen) (exe := true)
  writeIfChanged (gen / "bin" / "leaner-cc") (stub "cc" gen) (exe := true)
  let r : Cc := { dir := gen, cc, sysroot := t, compile, extra, relC, rtC, linkCc, link, relLd, ident }
  writeIfChanged (gen / "toolchain.json") ((Lean.toJson r).pretty ++ "\n")
  writeIfChanged (gen / "link.args") (String.join (link.map (fun arg => shq arg ++ "\n")).toList)
  return r

def loadCc (d : FilePath) : JobM Cc := do
  let f := d / "toolchain.json"
  let some txt := (← IO.FS.readFile f |>.toBaseIO).toOption | error s!"leaner toolchain: -K leanercc={d}: no {f} (lake query leanercc in leaner's checkout writes it)"
  match Lean.Json.parse txt >>= Lean.fromJson? (α := Cc) with
  | .ok r => return r
  | .error e => error s!"leaner toolchain: {f}: {e}"

target leanercc : Cc := do
  configCheck
  Job.async (match get_config? leanercc with | some d => loadCc d | none => resolveCc)

def Cc.thin (cc : Cc) : Bool :=
  cc.cc == "clang" && cc.relC.contains "-flto=thin" && cc.link.contains "-fuse-ld=lld"

def hplLinkArgs (cc : Cc) (quote : String → String := id) (link : Array String := cc.link) : JobM (Array String) := do
  unless cc.thin do return link
  let dir := (← getWorkspace).root.buildDir / "hpl-thinlto"
  let budget := if bootStage then "4g" else "1g"
  let jobs := if bootStage then cc.relLd.filter (·.startsWith "-Wl,--thinlto-jobs=") else #[]
  return link ++ jobs ++ #["-Xlinker", quote s!"--thinlto-cache-dir={dir}", s!"-Wl,--thinlto-cache-policy=prune_interval=0s:cache_size_bytes={budget}"]

def writeLinkArgs (mod : Module) (cc : Cc) : JobM Unit := do
  let f := mod.pkg.buildDir / "leaner-link.args"
  let link := #[shq s!"@{cc.dir / "link.args"}"]
  let args := cc.relLd ++ (← hplLinkArgs cc shq link)
  let s := (if (← keepSyms) then "-Wl,--eh-frame-hdr\n" else "-s\n") ++ args.foldl (fun a s => a ++ s ++ "\n") ""
  writeIfChanged f s
  addPureTrace (s, cc.link) "hpl link args"

def splitK : BaseIO String := return match get_config? split with
  | some k => if k == "auto" || k.toNat?.any (· > 0) then k else ""
  | none => ""
def cloneArgs (mod : Module) : BaseIO (Array String) := do
  let dev ← isDev
  let profile := if dev && !bootStage then #["--debug"] else #[]
  let lowest := (← optLevel) == 0 && ((dev && !bootStage) || (← splitK) == "auto")
  return profile ++ (if lowest then #["-O0"] else #[]) ++ (if listed (get_config? bootplain) mod.name then #[] else words ((get_config? args).getD ""))

def unitsOn : BaseIO Bool := do
  if bootStage || (← bcMode) || !(← splitK).isEmpty then return false
  return (get_config? units).getD ((← IO.getEnv "LEANER_UNITS").getD "") == "1"

def unitStore : IO FilePath := do
  if let some d := (← IO.getEnv "LEANER_STORE").filter (· != "") then return FilePath.mk d / "units"
  if let some d := (← IO.getEnv "XDG_CACHE_HOME").filter (· != "") then return FilePath.mk d / "hpl" / "store" / "v1" / "units"
  let some h := (← IO.getEnv "HOME").filter (· != "") | throw (IO.userError "leaner: the unit store needs LEANER_STORE, XDG_CACHE_HOME or HOME")
  return FilePath.mk h / ".cache" / "hpl" / "store" / "v1" / "units"

def unitList (c : FilePath) : IO (Option (String × Array String)) := do
  let some t := (← IO.FS.readFile (c.withExtension "units") |>.toBaseIO).toOption | return none
  match (t.splitOn "\n").filter (!·.isEmpty) with
  | hh :: hs => return some (hh, hs.toArray)
  | [] => return none

def hpliDir : FetchM FilePath := return (← getWorkspace).root.buildDir / "hpli"

def hplImports (mod : Module) : FetchM (Job Unit) := do
  let dir ← hpliDir
  let mut ours := #[]
  for m in (← (← mod.transImports.fetch).await) do
    if (← (← modArgs m).await).isSome then ours := ours.push m; continue
    let i := Lean.modToFilePath dir m.name "hpli"
    if ← i.pathExists then IO.FS.removeFile i
  return Job.mixArray (← ours.mapM fun m => fetch (m.facet `leanerI))

def privImports (mod : Module) : FetchM (Job Unit) := do
  let mut js := #[]
  for m in (← (← mod.transImports.fetch).await) do
    if (← (← m.input.fetch).await).header.isModule then js := js.push (← m.oleanPrivate.fetch)
  return Job.mixArray js

def leanViaHpl (mod : Module) : FetchM Bool := do
  let some hpl := (← getWorkspace).findLeanExe? `leaner | return false
  return mod.pkg.keyName != hpl.pkg.keyName && (← mod.pkg.isArtifactCacheWritable) && mod.weakLeanArgs.isEmpty && mod.leanArgs.isEmpty

def leanExts : Array String := #["olean", "olean.server", "olean.private", "ilean", "ir.sig", "ir", "c"]

def hplProc (cFile : FilePath) (args : IO.Process.SpawnArgs) : LogIO Unit := do
  let out ← rawProc args
  let text := out.stdout ++ out.stderr
  let logFile := cFile.withExtension "log"
  IO.FS.writeFile logFile text
  if out.exitCode = 0 then
    unless text.isEmpty do logInfo s!"{logFile}: {(text.splitOn "\n").length - 1} lines of leaner output"
  else
    logOutput out logInfo
    error s!"external command '{args.cmd}' exited with code {out.exitCode}"

target hplBin : FilePath := do
  if let some p ← givenExe then
    unless ← p.pathExists do error s!"LEANER_EXE={p}: no such file"
    return ← Job.async do addTrace (← computeTrace p); return p
  if bootStage then error "-K stage=2: set LEANER_EXE to the leaner that compiles leaner's modules"
  let some hpl := (← getWorkspace).findLeanExe? `leaner | error "package `leaner` not required"
  hpl.exe.fetch

def exeRoot (mod : Module) : Bool := mod.pkg.leanExes.any fun e => (e.isRoot? mod.name).isSome

def ffiArchives (mod : Module) (args : Array String) : FetchM (Job (Array FilePath)) := do
  let hplRt := !(args.zip (args.drop 1)).any (· == ("--runtime", "lean"))
  unless hplRt && exeRoot mod do return .pure #[]
  let deps := (← (← mod.pkg.transDeps.fetch).await).push mod.pkg
  let mut js := #[]
  for dep in deps do
    for lib in dep.externLibs do js := js.push (← lib.static.fetch)
  return Job.collectArray js "hpl ffi archives"

def inputState (kind name : String) (env : Array (String × Option String)) : IO String := do
  match kind with
  | "path" => return match (← (FilePath.mk name).metadata.toBaseIO).toOption with
    | none => "none"
    | some m => if m.type == IO.FS.FileType.dir then "dir" else s!"{m.byteSize} {m.modified.sec} {m.modified.nsec}"
  | "env" =>
    let x ← match env.find? (·.1 == name) with
      | some (_, x) => pure x
      | none => IO.getEnv name
    return (x.map Lean.Json.str |>.getD .null).compress
  | _ =>
    if name == "/proc/self/exe" then return "hpl"
    return (← (IO.FS.realPath name).toBaseIO).toOption.map (·.toString) |>.getD "none"

def checkInputs (cFile : FilePath) (env : Array (String × Option String)) : IO Unit := do
  let stale : IO Unit := try IO.FS.removeFile (cFile.toString ++ ".trace") catch _ => pure ()
  let some st := (← (IO.FS.readFile (cFile.withExtension "inputs.state")).toBaseIO).toOption
    | if ← (cFile.withExtension "inputs").pathExists then stale
  for l in st.splitOn "\n" do
    if let [k, n, v] := l.splitOn "\t" then
      if (← inputState k n env) != v then stale; return

def recordInputs (cFile : FilePath) (env : Array (String × Option String)) (root : FilePath) : IO Unit := do
  let f := cFile.withExtension "inputs.state"
  let some txt := (← (IO.FS.readFile (cFile.withExtension "inputs")).toBaseIO).toOption
    | try IO.FS.removeFile f catch _ => pure ()
  let mut out := ""
  for l in txt.splitOn "\n" do
    if let [k, n] := l.splitOn "\t" then
      if k == "env" || k == "real" || (k == "path" && !n.startsWith (root.toString ++ "/")) then
        out := out ++ s!"{k}\t{n}\t{← inputState k n env}\n"
  IO.FS.writeFile f out

def hasPair (args : Array String) (a b : String) : Bool := (args.zip (args.extract 1 args.size)).any (· == (a, b))

def cacheApplies (args : Array String) : Bool :=
  !args.any (["--report", "--json", "--explain", "--profile", "--trace", "--trace-fn", "--expect", "--expect-write"].contains ·) &&
  !hasPair args "-Z" "allow-boxed"

def inLibrary (mod : Module) : Bool := mod.pkg.leanLibs.any (·.name == mod.lib.name)

def applicationParts (mod : Module) (args : Array String) : FetchM String := do
  if (get_config? split).isSome then return ← splitK
  if bootStage || !exeRoot mod || inLibrary mod || (← isDev) || (← bcMode) || (← optLevel) != 3 || (← unitsOn) then return ""
  if hasPair args "--runtime" "lean" || hasPair args "-Z" "allow-rt" ||
      args.any (["--split", "--units", "--profile", "--trace", "--trace-fn", "--ffi", "--debug", "-O0", "-O1"].contains ·) then return ""
  for m in (← (← mod.transImports.fetch).await) do
    if (← (← modArgs m).await).isSome then
      unless (← (← leanercc.fetch).await).thin do return ""
      let deps := (← (← mod.pkg.transDeps.fetch).await).push mod.pkg
      return if deps.any (!·.externLibs.isEmpty) then "" else "1"
  return ""

module_facet leanerC (mod : Module) : FilePath := do
  configCheck
  let some args ← (← modArgs mod).await | error s!"leanerC: `{mod.name}` is not compiled by leaner"
  let args := args ++ (← cloneArgs mod)
  let k ← applicationParts mod args
  let args := args ++ (if k.isEmpty then #[] else #["--split", k]) ++ (if ← unitsOn then #["--units"] else #[])
  let exeJob ← hplBin.fetch
  let setupJob ← mod.setup.fetch
  let cFile := mod.pkg.irDir / "hpl" / (mod.name.toString ++ ".c")
  let setupFile := cFile.withExtension "setup.json"
  let hpli ← hpliDir
  let leanBase := mod.pkg.irDir / "hpl" / "lean" / mod.name.toString
  let cache ← leanViaHpl mod
  let depHashJob ← mod.depHash.fetch
  let ffiJob ← ffiArchives mod args
  ((((exeJob.zipWith (fun a b => (a, b)) setupJob).zipWith (fun a b => (a, b)) depHashJob).zipWith (fun a _ => a) (← hplImports mod)).zipWith (fun a _ => a) (← privImports mod)).zipWith (fun a b => (a, b)) ffiJob |>.mapM
      fun (((exe, setup), depHash), ffi) => do
    addTrace (← computeTrace (TextFilePath.mk mod.leanFile))
    addPureTrace args "hpl args"
    for a in ffi do addTrace (← computeTrace a)
    let args := args ++ ffi.flatMap fun a => #["--ffi", a.toString]
    let root := (← getLeanInstall).sysroot
    let hplEnv := #[("LEAN_PATH", some (← getWorkspace).augmentedLeanPath.toString), ("LEAN_SYSROOT", some root.toString)]
    checkInputs cFile hplEnv
    buildFileUnlessUpToDate' cFile do
      removeFileIfExists (cFile.withExtension "link")
      IO.FS.createDirAll leanBase.parent.get!
      for ext in leanExts do removeFileIfExists (leanBase.addExtension ext)
      IO.FS.writeFile setupFile (Lean.toJson setup).pretty
      hplProc cFile { cmd := exe.toString, env := hplEnv
                      args := #[mod.leanFile.toString, "-o", cFile.toString, "--setup", setupFile.toString, "--dep-hash", toString depHash, "--hpli", hpli.toString,
                                "--c-header", (cFile.withExtension "h").toString] ++
               args ++
               (if cache then #["--lean-out", leanBase.toString] else #[]) ++
               (if get_config? passcache == some "0" || !cacheApplies args then #[] else #["--pass-cache", (mod.pkg.irDir / "hpl" / "passcache").toString]) }
      recordInputs cFile hplEnv root
      if cache then
        let art (ext : String) : JobM ArtifactDescr := return (← cacheArtifact (leanBase.addExtension ext) ext).descr
        let part (ext : String) : JobM (Option ArtifactDescr) := if setup.isModule then some <$> art ext else pure none
        (← getLakeCache).writeOutputs mod.pkg.cacheScope depHash ({
          isModule := setup.isModule, olean := ← art "olean", oleanServer? := ← part "olean.server", oleanPrivate? := ← part "olean.private"
          ilean := ← art "ilean", irSig? := ← part "ir.sig", ir? := ← part "ir", c? := some (← cacheArtifact cFile "c").descr } : ModuleOutputDescrs)
    return cFile

@[«module_facet»] abbrev elabArts_modFacet := Lake.DSL.mkModuleFacetDecl ModuleOutputArtifacts `elabArts fun mod => do
  let lake : FetchM (Job ModuleOutputArtifacts) := Module.elabArtsFacetConfig.run mod
  if !(← leanViaHpl mod) then return ← lake
  let some _ ← (← modArgs mod).await | lake
  let hc := (← fetch (mod.facet `leanerC)).mapResult fun | .ok _ s | .error _ s => .ok () {s with log := {}}
  hc.bindM fun _ => lake

module_facet leanerI (mod : Module) : FilePath := do
  let i := Lean.modToFilePath (← hpliDir) mod.name "hpli"
  (← fetch (mod.facet `leanerC)).mapM fun c => do
    setTrace (← computeTrace (TextFilePath.mk (c.withExtension "hpli")))
    buildFileUnlessUpToDate' i (text := true) do
      IO.FS.createDirAll i.parent.get!
      IO.FS.writeFile i (← IO.FS.readFile (c.withExtension "hpli"))
    return i

module_facet leanerH (mod : Module) : FilePath := do
  (← fetch (mod.facet `leanerC)).mapM fun c => do
    let h := c.withExtension "h"
    setTrace (← computeTrace (TextFilePath.mk h))
    return h

def ccO (o : FilePath) (srcJob : Job (FilePath × Cc)) (weak : Array String) (trace : Cc → Array String) : SpawnM (Job FilePath) :=
  srcJob.mapM fun (src, cc) => do
    addLeanTrace
    addPureTrace cc.ident "c compiler"
    addPureTrace (trace cc) "traceArgs"
    addPlatformTrace
    let art ← buildArtifactUnlessUpToDate o (ext := "o") do
      let lean ← getLeanInstall
      createParentDirs o
      proc { cmd := cc.compile[0]!, args := cc.compile.extract 1 cc.compile.size ++ #["-c", "-o", o.toString, src.toString, "-I", lean.includeDir.toString] ++
        lean.cFlags ++ weak ++ trace cc ++ cc.extra }
    return art.path

def unitArgs (mod : Module) (cc : Cc) (dev : Array String) : Array String :=
  mod.leancArgs ++ #["-DLEAN_EXPORTING", "-ffunction-sections"] ++ cc.relC ++ cc.rtC ++ dev

def unitCc (mod : Module) (lean : LeanInstall) (dev : Array String) (cc : Cc) : Array String × String :=
  let args := #["-I", lean.includeDir.toString] ++ lean.cFlags ++ mod.weakLeancArgs ++ unitArgs mod cc dev ++ cc.extra
  (args, toString (hash ("\n".intercalate (cc.ident :: cc.compile.toList ++ args.toList))))

def unitPut (cc : Cc) (o src : FilePath) (args : Array String) (what : String) : JobM Unit := do
  unless ← o.pathExists do
    unless ← src.pathExists do error s!"leaner: {what}: no {src} (rebuild the module that lists it)"
    createParentDirs o
    let tmp := FilePath.mk s!"{o}.tmp{← IO.monoNanosNow}"
    proc { cmd := cc.compile[0]!, args := cc.compile.extract 1 cc.compile.size ++ #["-o", tmp.toString, src.toString] ++ args }
    IO.FS.rename tmp o

def unitHead (mod : Module) (ccJob : Job Cc) (dir : FilePath) (hh : String) : SpawnM (Job FilePath) := do
  let dev ← devArgs
  ccJob.mapM fun cc => do
    let (args, key) := unitCc mod (← getLeanInstall) dev cc
    addPureTrace (hh, key) "hpl unit head"
    let h := (← unitStore) / "o" / key / s!"{hh}.h"
    let src := dir / s!"{hh}.h"
    unless ← h.pathExists do
      unless ← src.pathExists do error s!"leaner: unit head {hh}: no {src} (rebuild the module that lists it)"
      createParentDirs h
      let tmp := FilePath.mk s!"{h}.tmp{← IO.monoNanosNow}"
      IO.FS.writeFile tmp (← IO.FS.readFile src)
      IO.FS.rename tmp h
    unitPut cc (h.addExtension (if cc.cc == "clang" then "pch" else "gch")) h (#["-x", "c-header"] ++ args) s!"unit head {hh}"
    return h

def unitObj (mod : Module) (ccJob : Job Cc) (headJob : Job FilePath) (src : FilePath) (h : String) : SpawnM (Job FilePath) := do
  let dev ← devArgs
  (ccJob.zipWith Prod.mk headJob).mapM fun (cc, head) => do
    let (args, key) := unitCc mod (← getLeanInstall) dev cc
    addPureTrace (h, key) "hpl unit"
    let o := (← unitStore) / "o" / key / s!"{h}.o"
    unitPut cc o src (#["-c", "-include", head.toString] ++ args) s!"unit {h}"
    return o

def hplObj (mod : Module) (ccJob : Job Cc) (cJob : Job FilePath) (c : FilePath) (o : FilePath) : SpawnM (Job FilePath) := do
  let srcJob ← (cJob.zipWith (fun _ cc => cc) ccJob).mapM fun cc => do
    setTrace (← computeTrace (TextFilePath.mk c))
    return (c, cc)
  let args (cc : Cc) := mod.leancArgs ++ #["-DLEAN_EXPORTING", "-ffunction-sections"] ++ cc.relC ++ cc.rtC
  let dev ← devArgs
  if !(← bcMode) then return ← ccO o srcJob mod.weakLeancArgs (args · ++ dev)
  let bc := o.withExtension "bc"
  let bcJob ← ccO bc srcJob mod.weakLeancArgs (args · ++ #["-O1", "-emit-llvm"])
  let bcSrc ← (bcJob.zipWith (fun p cc => (p, cc)) ccJob).mapM fun (p, cc) => do setTrace (← computeTrace p); return (p, cc)
  ccO o bcSrc mod.weakLeancArgs (args · ++ #["-Wno-unused-command-line-argument"] ++ dev)

module_facet leanerO (mod : Module) : FilePath := do
  let some args ← (← modArgs mod).await | mod.oExport.fetch
  let ccJob ← leanercc.fetch
  let cJob ← fetch (mod.facet `leanerC)
  let c := mod.pkg.irDir / "hpl" / (mod.name.toString ++ ".c")
  let main ← hplObj mod ccJob cJob c (mod.irDir / "hpl" / (mod.name.toString ++ ".o"))
  let k ← applicationParts mod (args ++ (← cloneArgs mod))
  let inLib := inLibrary mod
  let out := mod.irDir / "hpl" / (mod.name.toString ++ if inLib then ".all.o" else ".all.a")
  let link (objs : Array (Job FilePath)) : SpawnM (Job FilePath) := ((Job.collectArray objs "hpl objects").zipWith (fun os cc => (os, cc)) ccJob).mapM fun (os, cc) => do
    addPlatformTrace
    if inLib then
      let args ← hplLinkArgs cc
      addPureTrace (cc.linkCc, args) "hpl partial link"
      let art ← buildArtifactUnlessUpToDate out (ext := "o") do
        proc { cmd := cc.linkCc, args := #["-r", "-nostdlib", "-o", out.toString] ++ os.map (·.toString) ++ args }
      return art.path
    else
      let ar := (← getLeanInstall).ar
      addPureTrace ar.toString "hpl object archive"
      let art ← buildArtifactUnlessUpToDate out (ext := "a") do
        removeFileIfExists out
        createParentDirs out
        proc { cmd := ar.toString, args := #["rcsD", out.toString] ++ os.map (·.toString) }
      return art.path
  let part (i : Nat) := c.withExtension s!"part{i}.c"
  let fixed ← (List.range (k.toNat?.getD 0)).toArray.mapM fun i => hplObj mod ccJob cJob (part (i + 1)) ((part (i + 1)).withExtension "o")
  let units ← unitsOn
  let root := exeRoot mod
  let closure ← if units && root then (← mod.transImports.fetch).await else pure #[]
  let mut others := #[]
  for m in closure do
    if (← (← modArgs m).await).isSome then others := others.push (m.pkg.irDir / "hpl" / (m.name.toString ++ ".c"))
  cJob.bindM fun _ => do
    setTrace nilTrace
    let mut seen : Std.HashSet String := {}
    let mut heads : Std.HashMap String (Job FilePath) := {}
    let mut want := #[]
    for f in if units then #[c] ++ others else #[] do
      let some (hh, hs) ← unitList f | continue
      let dir := f.withExtension "u"
      let head ← match heads[hh]? with
        | some j => pure j
        | none => unitHead mod ccJob dir hh
      heads := heads.insert hh head
      for h in hs do
        unless seen.contains h do
          seen := seen.insert h
          want := want.push (← unitObj mod ccJob head (dir / s!"{h}.c") h)
    let mut objs := #[main] ++ fixed ++ (if root then want else #[])
    if k == "auto" then
      while ← (part objs.size).pathExists do objs := objs.push (← hplObj mod ccJob cJob (part objs.size) ((part objs.size).withExtension "o"))
    let h ← IO.FS.readFile (c.withExtension "h") |>.toBaseIO
    if let .ok h := h then
      if (h.splitOn "hpl_sig_").length > 1 || (h.splitOn "hpl_layout_").length > 1 then
        let glue := c.withExtension "ffi.c"
        let text := "#define HPL_FFI_IMPL\n#include <lean/lean.h>\n" ++ h
        if (← IO.FS.readFile glue |>.toBaseIO).toOption != some text then IO.FS.writeFile glue text
        objs := objs.push (← hplObj mod ccJob cJob glue (glue.withExtension "o"))
    let obj ← if objs.size == 1 then pure main else link objs
    let obj := if root then obj else obj.zipWith (fun p _ => p) (Job.mixArray want)
    (obj.zipWith Prod.mk ccJob).mapM fun (path, cc) => do
      unless bootStage do writeLinkArgs mod cc
      if exeRoot mod then
        let f := mod.pkg.buildDir / s!"leaner-link-{mod.name}.args"
        let t := (← IO.FS.readFile (c.withExtension "link") |>.toBaseIO).toOption.getD ""
        writeIfChanged f t
        addPureTrace t "hpl executable link args"
      return path

def selfObj (mod : Module) (e : Bool) : FetchM (Job FilePath) := do
  unless listed ((← IO.getEnv "HPL_SELF_O0").map (·.replace " " ",")) mod.name do
    return ← if e then mod.oExport.fetch else mod.o.fetch
  buildLeanO (mod.irPath (if e then "O0.c.o.export" else "O0.c.o")) (← mod.c.fetch) mod.weakLeancArgs
    (mod.leancArgs ++ (if e then #["-DLEAN_EXPORTING"] else #[]) ++ #["-O0"])

module_facet selfOE (mod : Module) : FilePath := selfObj mod true
module_facet selfON (mod : Module) : FilePath := selfObj mod false

def hplFacets (e : Bool) : Array (ModuleFacet FilePath) :=
  if bootStage then #[⟨Module.facetKind ++ `leanerO, FamilyOut.fam_eq⟩]
  else if e then #[⟨Module.facetKind ++ `selfOE, FamilyOut.fam_eq⟩] else #[⟨Module.facetKind ++ `selfON, FamilyOut.fam_eq⟩]

def userModules (exe : Lean.Name) (roots : Array Lean.Name) : FetchM (Array Module) := do
  let some e := (← getWorkspace).findLeanExe? exe | error s!"userModules: no executable {exe}"
  let main := (← (← e.root.transImports.fetch).await).push e.root
  let mut out := #[]
  for r in roots do
    let some m ← findModule? r | error s!"userModules: no module {r}"
    for u in (← (← m.transImports.fetch).await).push m do
      unless main.any (·.name == u.name) || out.any (·.name == u.name) do out := out.push u
  return out

def userRoots : Array Lean.Name := #[`Hpl, `Leaner.Annot]

def ownHashes (exe : Lean.Name) (roots : Array Lean.Name := #[]) : FetchM (Job FilePath) := do
  let some e := (← getWorkspace).findLeanExe? exe | error s!"ownHashes: no executable {exe}"
  let mods := (← (← e.root.transImports.fetch).await).push e.root ++ (← userModules exe roots)
  let hs ← mods.mapM fun m => return (← m.depHash.fetch).map fun h => s!"{Lean.mkModuleInitializationFunctionName m.name m.pkg.id?} {h}"
  let c := e.pkg.buildDir / "hpl-own" / s!"{exe}.c"
  let srcJob ← (Job.collectArray hs).mapM fun rows => do
    writeIfChanged c s!"#include <lean/lean.h>\nLEAN_EXPORT lean_obj_res hpl_own_dep_hashes(void) \{ return lean_mk_string(\"{"\\n".intercalate rows.toList}\"); }\n"
    setTrace (← computeTrace (TextFilePath.mk c))
    return c
  buildO (c.withExtension "o") srcJob #["-I", (← getLeanIncludeDir).toString, "-fPIC"] #[] (← getLeanCc)

target ownHashesHpl : FilePath := ownHashes `leaner userRoots

target userObjHpl : FilePath := do
  let objs ← (← userModules `leaner userRoots).flatMapM fun m => (hplFacets true).mapM (·.fetch m)
  let dir := (← getWorkspace).root.buildDir
  let out := dir / "hpl-own" / "hpl-user.o"
  let profile ← if bootStage then do pure (some (← (← leanercc.fetch).await)) else pure none
  (Job.collectArray objs "hpl user modules").mapM fun os => do
    let (cmd, args) ← match profile with
      | some cc => pure (cc.linkCc, ← hplLinkArgs cc)
      | none => pure ((← getLeanCc).toString, #[])
    addPureTrace (cmd, args, os.size) "hpl user modules partial link"
    let art ← buildArtifactUnlessUpToDate out (ext := "o") do
      createParentDirs out
      proc { cmd, args := #["-r", "-nostdlib", "-o", out.toString] ++ os.map (·.toString) ++ args }
    if bootStage then
      writeIfChanged (dir / "leaner-link.args") (String.join (args.map (fun arg => shq arg ++ "\n")).toList)
      addPureTrace args "hpl link args"
    if let some f := get_config? hot then addTrace (← computeTrace (TextFilePath.mk f))
    return art.path

target ownHashesTest : FilePath := ownHashes `hpltest

def hotArgs : Array String := match get_config? hot with
  | some f => #[s!"-Wl,--symbol-ordering-file={f}", "-Wl,--no-warn-symbol-ordering"]
  | none => #[]

def primTableImportsFile : FilePath := hplDir / "Hpl" / "Sem" / "LeanLib" / "Table" / "Imports.lean"

def toolchainModules (lib : FilePath) : IO (Array String) := do
  let mut ms := #[]
  for root in ["Init", "Std", "Lean"] do
    if ← (lib / (root ++ ".olean")).pathExists then ms := ms.push root
    if ← (lib / root).isDir then
      for f in ← (lib / root).walkDir do
        if f.extension == some "olean" then
          ms := ms.push (".".intercalate ((f.withExtension "").components.drop lib.components.length))
  return ms.qsort (· < ·)

def writePrimTableImports (lib : FilePath) : IO Unit := do
  let ms ← toolchainModules lib
  writeIfChanged primTableImportsFile (String.join ("module\n\n" :: ms.toList.map (s!"import all {·}\n")))

#eval do writePrimTableImports ((← Lean.findSysroot) / "lib" / "lean")

target primTableImports : Unit := Job.async do
  writePrimTableImports (← getLeanInstall).leanLibDir

def oracleModules : Array Lean.Name := #[`Hpl.Check.Cli, `Hpl.Check.LbCheck, `Hpl.Check.OracleKey, `Hpl.Check.Oracle, `Hpl.Check.OracleCache, `Hpl.Check.OracleGen, `Hpl.Check.OracleLcnf, `Hpl.Check.OracleOpts, `Hpl.Check.OraclePlant, `Hpl.Check.OracleVerdict, `Hpl.Check.OracleReach, `Hpl.Check.OracleTables, `Hpl.Check.PlaceDiag, `Hpl.Check.SemCheck]

lean_lib HplOracle where
  roots := oracleModules
  globs := oracleModules.map .one
  moreLeancArgs := selfCArgs
  nativeFacets := hplFacets

lean_lib Gear where
  srcDir := "gear"
  globs := #[.andSubmodules `Gear]
  moreLeancArgs := selfCArgs
  nativeFacets := hplFacets

lean_lib Leaner where
  roots := #[`Leaner.Annot]
  globs := #[.andSubmodules `Leaner.Annot]
  moreLeancArgs := selfCArgs
  nativeFacets := hplFacets

lean_lib Hpl where
  roots := #[`Hpl.Back, `Hpl.Base, `Hpl.Driver, `Hpl.Front, `Hpl.Pass, `Hpl.Sem, `Hpl.Spec]
  globs := #[.one `Hpl, .submodules `Hpl.Back, .submodules `Hpl.Base, .submodules `Hpl.Driver, .submodules `Hpl.Front, .submodules `Hpl.Pass, .submodules `Hpl.Sem, .submodules `Hpl.Spec]
  moreLeancArgs := selfCArgs
  nativeFacets := hplFacets

lean_lib HplSpecs where
  globs := #[.andSubmodules `Hpl.Specs]

lean_lib GearSpecs where
  srcDir := "gear"
  globs := #[.andSubmodules `GearSpecs]

@[default_target]
lean_exe leaner where
  root := `Main
  needs := #[`@/HplRt]
  moreLinkObjs := #[`@/ownHashesHpl, `@/userObjHpl]
  supportInterpreter := true
  moreLeancArgs := selfCArgs
  moreLinkArgs := hotArgs ++ (if bootStage then #["@.lake/build/leaner-link.args"] else #[])
  nativeFacets := hplFacets
