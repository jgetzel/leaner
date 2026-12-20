module

public import Hpl.Driver.DriverMain
public import Hpl.Driver.Driver.Compile
import Hpl.Driver.Driver.Stages
import Lean.Elab.Import

public section

namespace Hpl.DriverIOImpl
open Lean Hpl.Spec.Driver Hpl.Driver

def nodeIO (p : String) : IO Node := do
  let fp : System.FilePath := p
  if ← fp.isDir then return .dir
  match ← (IO.FS.readBinFile fp).toBaseIO with
  | .ok b => return .file b
  | .error _ => return .absent

private def copyName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (copyName p) (String.ofList s.toList)
  | .num p n => .num (copyName p) n.repr.toNat!

private unsafe def oleanImportsImpl (fs : List String) : IO (List (List Name)) := do
  let mut ls := #[]
  for f in fs do
    match ← (readModuleData f).toBaseIO with
    | .ok (md, region) =>
      ls := ls.push (md.imports.toList.map (copyName ·.module))
      region.free
    | .error _ => ls := ls.push []
  return ls.toList

@[implemented_by oleanImportsImpl] private opaque oleanImports (fs : List String) : IO (List (List Name))

private def headerImports (f : String) : IO (List Name) := do
  let (is, _, _) ← Elab.parseImports (← IO.FS.readFile f) f
  return is.toList.map (·.module)

private def sysrootIO (path : Option String) : IO IO.Process.Output := do
  try IO.Process.output { cmd := "lean", args := #["--print-prefix"], env := #[("PATH", path)] }
  catch e => return { exitCode := 127, stdout := "", stderr := toString e }

structure Live extends Session where
  pause : Pause (UInt32 × Option Assemble.At)

private def staged (s : Session) (x : CoreM (Pause (UInt32 × Option Assemble.At))) :
    IO (Answer ⊕ (Live × Mid.Staged)) := do
  match ← (x.toIO s.ctx s.state).toBaseIO with
  | .ok (pause, state) => return .inr ({ s with state, pause }, pause.st)
  | .error e =>
    Hpl.Io.eline e
    return .inl { exit := 1, writes := s.writes }

private def front (fe : FrontEnd) (lib : LibTable) (key : Key) (inputs : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) :
    IO (Answer ⊕ (Live × Mid.Staged)) := do
  match ← (try fe.run inputs toolRead lib key.opts key.cmd catch e => do IO.eprintln e; pure (.exit 1)) with
  | .exit exit writes => return .inl { exit, writes }
  | .session s => staged s (s.start {})

private def resume (l : Live) (sk : Mid.Skip) (outs : Array Mid.Out) : IO (Answer ⊕ (Live × Mid.Staged)) :=
  staged { l.toSession with writes := l.writes ++ outputWrites outs } (do
    outs.forM l.pause.play
    l.start sk)

private def back (l : Live) (bi : Mid.BackIn) : IO Answer := do
  let writes := l.writes ++ outputWrites bi.outs
  match ← ((l.pause.back bi).toIO l.ctx l.state).toBaseIO with
  | .ok ((exit, asm), _) => return { exit, writes, asm }
  | .error e =>
    Hpl.Io.eline e
    return { exit := 1, writes }

private def withTools {α : Type} (ins : List String) (x : Hpl.Io.ToolRead → IO α) : IO (α × List String) := do
  let reads ← IO.mkRef (#[] : Array String)
  let a ← x fun p => reads.modify (·.push p.toString)
  let seen : Std.HashSet String := ins.foldl (·.insert ·) {}
  let (_, extra) := (← reads.get).foldl (init := (seen, #[])) fun (s, acc) p => if s.contains p then (s, acc) else (s.insert p, acc.push p)
  return (a, ins ++ extra.toList)

def callIO (fe : FrontEnd) (lib : LibTable) : (o : Op Live) → IO (o.Ans × List String)
  | .sysroot p => return (← sysrootIO p, [])
  | .header f => return (← headerImports f, [f])
  | .imports fs => return (← oleanImports fs, fs)
  | .gather key none ins => do
    let env : Std.HashMap String (Option String) := key.env.foldl (fun m (v, x) => m.insert v x) {}
    let inputs : Hpl.Io.Ctx := {
      ins := ins.foldl (fun s (p : String) => s.insert (Hpl.Io.key p)) {},
      env, app := key.app, compilerHash? := key.compilerHash?, cwd := key.cwd, sysroot := key.sysroot, searchPath := key.searchPath, runtimePath := key.runtimePath }
    withTools ins (front fe lib key inputs)
  | .gather _ (some (l, sk, outs)) ins => return (← resume l sk outs, ins)
  | .back l ins bi => return (← back l bi, ins)

@[instance_reducible] def driverIO (fe : FrontEnd) (lib : LibTable) : DriverIO (effects Live) IO where
  node := nodeIO
  realPath p := do try return some (← IO.FS.realPath p).toString catch _ => return none
  getEnv v := IO.getEnv v
  call := callIO fe lib
  clock := IO.monoMsNow
  writeFile p b := do
    let fp : System.FilePath := p
    if ← (do return (← fp.metadata).type != .file : IO Bool) <|> pure false then IO.FS.writeBinFile fp b else
    if let some d := fp.parent then if d.toString != "" then IO.FS.createDirAll d
    let tmp := p ++ s!".hpl-tmp{← IO.Process.getPID}"
    IO.FS.writeBinFile tmp b
    IO.FS.rename tmp p
  mkdir p := IO.FS.createDirAll p
  remove p := try IO.FS.removeFile p catch _ => pure ()
  print e l := if e then Hpl.Io.eline l else IO.println l
  declare _ := pure ()

def run (lib : LibTable) (fe : FrontEnd) (args : List String) : IO UInt32 := do
  @runArgs Live lib IO _ (driverIO fe lib) args

end Hpl.DriverIOImpl
