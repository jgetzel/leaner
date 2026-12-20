module

public import Lean.Environment

public section

namespace Hpl.Io

structure Ctx where
  ins : Std.HashSet String
  env : Std.HashMap String (Option String)
  app : System.FilePath
  compilerHash? : Option String
  cwd : System.FilePath
  sysroot : System.FilePath
  searchPath : Lean.SearchPath
  runtimePath : Lean.SearchPath

inductive Write where
  | put (b : ByteArray)
  | append (b : ByteArray)

abbrev Writes := Array (String × Write)

abbrev ToolRead := System.FilePath → IO Unit

def eprint (s : String) : IO Unit := IO.eprint s

def eline {α : Type} [ToString α] (x : α) : IO Unit := IO.eprintln x

def toolchainArchives : List String :=
  ["libInit.a", "libStd.a", "libLean.a", "libLake.a", "libleancpp.a", "libLeanc.a", "libLeanChecker.a", "libLeanExport.a", "libLeanIR.a",
   "libleanmanifest.a", "libinitialize_minimal.a", "libmimalloc_paranoid.a"]

def key (p : System.FilePath) : String := p.normalize.toString

private def undeclared (what : String) : IO α :=
  throw (.userError s!"leaner: internal: undeclared read of {what} (the driver's inputs, Hpl/Driver/DriverMain.lean)")

private def Ctx.need (io : Ctx) (p : System.FilePath) : IO Unit := do
  unless io.ins.contains (key p) do undeclared p.toString

def Ctx.readFile (io : Ctx) (p : System.FilePath) : IO String := do io.need p; IO.FS.readFile p
def Ctx.readBinFile (io : Ctx) (p : System.FilePath) : IO ByteArray := do io.need p; IO.FS.readBinFile p
def Ctx.pathExists (io : Ctx) (p : System.FilePath) : IO Bool := do io.need p; p.pathExists
private def Ctx.isDir (io : Ctx) (p : System.FilePath) : IO Bool := do io.need p; p.isDir

def readCache? (p : System.FilePath) : IO (Option String) := try some <$> IO.FS.readFile p catch _ => pure none
def readBinCache? (p : System.FilePath) : IO (Option ByteArray) := try some <$> IO.FS.readBinFile p catch _ => pure none

def installBlob (p : System.FilePath) (b : ByteArray) (replace : Bool) : IO Unit := do
  if !replace && (← p.pathExists) then return
  if let some d := p.parent then IO.FS.createDirAll d
  let tmp : System.FilePath := p.toString ++ s!".tmp{← IO.Process.getPID}.{← IO.monoNanosNow}"
  let h ← IO.FS.Handle.mk tmp .writeNew
  try
    h.write b
    h.flush
    if replace then IO.FS.rename tmp p
    else discard <| (IO.FS.hardLink tmp p).toBaseIO
  finally
    try IO.FS.removeFile tmp catch _ => pure ()

def writeBlob (p : System.FilePath) (b : ByteArray) : IO Unit :=
  installBlob p b false

def readScratch (p : System.FilePath) : IO ByteArray := IO.FS.readBinFile p
def writeScratch (p : System.FilePath) (b : ByteArray) : IO Unit := IO.FS.writeBinFile p b
def scratchDir : IO System.FilePath := IO.FS.createTempDir
def removeScratchDir (d : System.FilePath) : IO Unit := try IO.FS.removeDirAll d catch _ => pure ()

def readForPrint (p : System.FilePath) : IO String := IO.FS.readFile p

def Ctx.getEnv (io : Ctx) (v : String) : IO (Option String) := do
  match io.env[v]? with
  | some x => return x
  | none => undeclared s!"the environment variable {v}"

def Ctx.realPath (io : Ctx) (p : System.FilePath) : IO System.FilePath := do
  io.need p
  if key p == "." then return io.cwd else IO.FS.realPath p

def Ctx.readFile? (io : Ctx) (p : System.FilePath) : IO (Option String) := do io.need p; try some <$> IO.FS.readFile p catch _ => pure none

private def under (d p : System.FilePath) : System.FilePath := if p.isAbsolute then p else d / p

def Ctx.findTool (io : Ctx) (toolRead : ToolRead) (name : String) : IO System.FilePath := do
  let cwd : System.FilePath := io.cwd
  if name.contains '/' then
    let p := under cwd name
    toolRead p
    return p
  for d in System.SearchPath.parse ((← io.getEnv "PATH").getD "") do
    let p := under cwd (if d.toString.isEmpty then "." else d) / name
    toolRead p
    if let .ok m ← p.metadata.toBaseIO then
      if m.type == .file then return p
  throw (.userError s!"no {name} on PATH")

def depPaths (txt : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut esc := false
  for c in (txt.replace "$$" "$").toList do
    if esc then
      esc := false
      if c == '\n' then
        unless cur.isEmpty do out := out.push cur
        cur := ""
      else if c == ' ' || c == '#' || c == '\\' then cur := cur.push c
      else cur := (cur.push '\\').push c
    else if c == '\\' then esc := true
    else if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      unless cur.isEmpty do out := out.push cur
      cur := ""
    else cur := cur.push c
  unless cur.isEmpty do out := out.push cur
  return out.toList.filter (!·.endsWith ":")

def Ctx.runTool (io : Ctx) (toolRead : ToolRead) (exe : System.FilePath) (args : Array String) (scratch : List System.FilePath := []) (dep : Option System.FilePath := none)
    (cwd : Option System.FilePath := none) : IO IO.Process.Output := do
  toolRead exe
  let args := match dep with | some d => args ++ #["-MD", "-MF", d.toString] | none => args
  let out ← IO.Process.output { cmd := exe.toString, args, cwd }
  if let some d := dep then
    match ← (IO.FS.readFile d).toBaseIO with
    | .ok txt =>
      let base := cwd.getD io.cwd
      let skip := scratch.map (·.toString)
      for p in depPaths txt do
        let fp := under base p
        unless skip.contains fp.toString do toolRead fp
    | .error e =>
      if out.exitCode == 0 then throw (.userError s!"leaner: internal: `{exe}` exited 0 without writing its dependency file {d} ({e})")
  return out

def Ctx.withSearchPath (io : Ctx) (x : IO α) : IO α := do
  let saved ← Lean.searchPathRef.get
  Lean.searchPathRef.set io.searchPath
  try x finally Lean.searchPathRef.set saved

def Ctx.runtime (io : Ctx) : Ctx := { io with searchPath := io.runtimePath }

def searchRoot {m : Type → Type} [Monad m] (dir file : System.FilePath → m Bool)
    (pkg : String) (sp : Lean.SearchPath) : m (Option System.FilePath × Array System.FilePath) := do
  let mut checked := #[]
  for p in sp do
    let d := p / pkg
    checked := checked.push d
    if ← dir d then return (some p, checked)
    let o := d.addExtension "olean"
    checked := checked.push o
    if ← file o then return (some p, checked)
  return (none, checked)

private def Ctx.findRoot? (io : Ctx) (pkg : String) : IO (Option System.FilePath) := do
  return (← searchRoot io.isDir io.pathExists pkg io.searchPath).1

def Ctx.findOLean? (io : Ctx) (mod : Lean.Name) : IO (Option System.FilePath) := do
  return (← io.findRoot? (mod.getRoot.toString (escape := false))).map (Lean.modToFilePath · mod "olean")

def oleanParts (o : System.FilePath) : List System.FilePath :=
  [o, o.addExtension "server", o.addExtension "private", o.withExtension "ir.sig", o.withExtension "ir"]

def privateArtifacts (a : Lean.ImportArtifacts) : Lean.ImportArtifacts := Id.run do
  let some o := a.olean? | return a
  let server := a.oleanServer?.getD (o.addExtension "server")
  let priv := a.oleanPrivate?.getD (o.addExtension "private")
  let sig := a.irSig?.getD (o.withExtension "ir.sig")
  let ir := a.ir?.getD (o.withExtension "ir")
  return .ofArrays #[#[o, server, priv], #[sig, ir]]

def Ctx.checkImported (io : Ctx) (env : Lean.Environment) (arts : Lean.NameMap Lean.ImportArtifacts := {}) : IO Unit := do
  for m in env.header.moduleNames do
    if let some a := arts.find? m then
      for f in a.toArrays.flatten do io.need f
    else match ← io.findOLean? m with
      | some o => for f in oleanParts o do io.need f
      | none => undeclared s!"the module {m} (not on the search path)"

def Ctx.importModules (io : Ctx) (imports : Array Lean.Import) (level : Lean.OLeanLevel := .private)
    (arts : Lean.NameMap Lean.ImportArtifacts := {}) : IO Lean.Environment := do
  let env ← io.withSearchPath (Lean.importModules imports {} (loadExts := false) (level := level) (arts := arts))
  io.checkImported env arts
  return env

def Ctx.moduleNameOfFileName (io : Ctx) (fname : System.FilePath) : IO Lean.Name := do
  let fname ← io.realPath fname
  let mut rootDir := io.cwd.normalize
  if !rootDir.toString.endsWith System.FilePath.pathSeparator.toString then
    rootDir := ⟨rootDir.toString ++ System.FilePath.pathSeparator.toString⟩
  if !rootDir.toString.isPrefixOf fname.normalize.toString then
    throw <| IO.userError s!"input file '{fname}' must be contained in root directory ({rootDir})"
  let fnameSuffix := fname.toString.drop rootDir.toString.length
  let modNameStr := System.FilePath.mk fnameSuffix.copy |>.withExtension ""
  return modNameStr.components.foldl Lean.Name.mkStr Lean.Name.anonymous

end Hpl.Io
