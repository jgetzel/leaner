import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: DeclaredInputs: "]
def main (args : List String) : IO UInt32 := finish "DeclaredInputs" do
  let d ← fresh args.head!
  for (k, t) in [("compile", "BigNat"), ("compile", "Tuple"), ("shared", "Closure")] do
    for r in ["a", "b", "u"] do
      let pc : Array String := if r == "u" then #[] else #["--pass-cache", (d / "pc").toString]
      discard <| okTail (← hplBin (#[s!"tests/{k}/{t}.lean", "-o", (d / s!"{t}.{r}.c").toString] ++ pc)) s!"hpl {t} ({r})"
    let ai := d / s!"{t}.a.inputs"
    must (← ai.pathExists) s!"{t}: no dependency file"
    for r in ["b", "u"] do
      let ri := d / s!"{t}.{r}.inputs"
      must ((← ri.pathExists) && (← IO.FS.readBinFile (d / s!"{t}.a.c")) == (← IO.FS.readBinFile (d / s!"{t}.{r}.c")))
        s!"{t}: run {r} wrote other C or no dependency file"
      must ((← IO.FS.readBinFile ai) == (← IO.FS.readBinFile ri)) s!"{t}: run {r} wrote another dependency file than run a"
    let it ← IO.FS.readFile ai
    must (it != "" && hasLn it s!"path\ttests/{k}/{t}.lean") s!"{t}: the dependency file does not list the source\n{it}"
  unless ← emitOnly do
    let x ← IO.FS.realPath ".lake/build/bin/leaner"
    let bf ← IO.FS.realPath "lakefile.lean"
    let b : FilePath := ".lake" / "boot" / "depfile"
    discard <| okTail (← exec "bootstrap/bootstrap.sh" #["depfile", x.toString] #[("BOOT_TARGET", some "Gear.Cache:leanerC")]) "bootstrap stage of Gear.Cache"
    let st := b / ".lake" / "build" / "ir" / "hpl" / "Gear.Cache.inputs.state"
    must (← st.pathExists) "the bootstrap stage's leanerC has no input state"
    must ((← IO.FS.readBinFile st).size > 0) "the bootstrap stage's leanerC has an empty input state"
    let bl := fun (env : Array (String × Option String)) => exec "lake" #["-f", bf.toString, "build", "--no-build", "Gear.Cache:leanerC"] (#[("LEANER_EXE", some x.toString)] ++ env) (some b)
    discard <| okTail (← bl #[]) "the bootstrap stage's leanerC has work on a second build"
    let c ← bl #[("HPL_CXX", some "/nonexistent")]
    must (c.code != 0) "the bootstrap stage's leanerC has no work with HPL_CXX changed"
  let real := (← runOk "lean --print-prefix" "lean" #["--print-prefix"]).trimAscii.toString
  let root ← IO.FS.realPath d
  let sys := root / "sys"
  let hpli := root / "hpli"
  let platform ← IO.FS.realPath "runtime/platform"
  let solver := sys / "bin" / "cadical"
  let sourceInterface := hpli / "Hpl" / "Annot" / "Expect.hpli"
  for f in [solver, sourceInterface] do
    IO.FS.createDirAll f.parent.get!
    if ← f.pathExists then IO.FS.removeFile f
  discard <| okTail (← exec "ln" #["-sfn", real ++ "/lib", (sys / "lib").toString]) "a stand-in toolchain"
  let state (p : String) : IO String := do
    match (← (FilePath.mk p).metadata.toBaseIO).toOption with
    | none => pure "none"
    | some m => pure (if m.type == .dir then "dir" else s!"{m.byteSize} {m.modified.sec} {m.modified.nsec}")
  for (rt, extra) in [("leaner", #["-Z", "allow-rt"]), ("lean", #["--explain"])] do
    let c := d / s!"Tool.{rt}.c"
    let env := #[("LEAN_SYSROOT", some sys.toString), ("LEANER_PLATFORM_DIR", some platform.toString)]
    discard <| okTail (← hplBin (#["tests/compile/BigNat.lean", "--runtime", rt, "--hpli", hpli.toString, "-o", c.toString] ++ extra) env)
      s!"leaner --runtime {rt} on a stand-in toolchain"
    let listed := ((← IO.FS.readFile (c.withExtension "inputs")).splitOn "\n").filterMap fun l =>
      match tabs l with | ["path", p] => some (FilePath.mk p) | _ => none
    let some runtimeOlean := listed.find? (·.fileName == some "HplRt.olean")
      | fail s!"--runtime {rt}: the dependency file does not list HplRt.olean"
    for f in [sys / "bin" / "leanc", sys / "include" / "lean" / "config.h", hpli / "HplRt.hpli", runtimeOlean.withExtension "hpli"] do
      must (!listed.contains f) s!"--runtime {rt}: the dependency file lists unused input {f}"
    let header := platform / "hpl_plat.h"
    must (listed.contains header == (rt == "hpl")) s!"--runtime {rt}: wrong dependency on {header}"
    for f in [solver, sourceInterface] do
      must (listed.contains f) s!"--runtime {rt}: the dependency file does not list {f}"
      let before ← state f.toString
      IO.FS.writeFile f "\n"
      try
        must ((← state f.toString) != before) s!"--runtime {rt}: the output is not out of date after {f} appeared"
      finally
        IO.FS.removeFile f
  return "BigNat, Tuple, Closure: a pass cache miss, a hit and no cache write the same C and dependency file; a bootstrap stage's leanerC is out of date when a variable hpl reads changes; " ++
    "both runtime modes track the SAT solver, source interfaces and runtime Lean artifacts, and hpl mode also tracks the platform header"
