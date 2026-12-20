import Leaner.Annot.Expect
import Harness.Checks

open System Harness.Base Harness.Drive
open Harness.Checks (records symOf)

private def checkInterface (src : FilePath) (rt kind : String) (flags : Array String) : IO Unit := do
  let (level, opt) := if flags.contains "-O0" then ("O0", "-O0") else ("release", "-O3")
  let tag := s!"{rt}-{level}-{kind}"
  let d := src / tag
  IO.FS.createDirAll d
  let exe := ((← IO.currentDir) / hplExe).toString
  let env := #[("LEAN_PATH", some s!"{d}:{(← IO.getEnv "LEAN_PATH").getD ""}")]
  let compileModule (m : String) : IO FilePath := do
    let c := d / s!"{m}.c"
    let o := c.withExtension "o"
    discard <| runOk s!"{tag} {m}" exe (#[s!"{m}.lean", "-Z", "typed", "--runtime", rt,
      "--strict", "--hpli", d.toString, "--lean-out", (d / m).toString, "-o", c.toString] ++ flags) env (some src)
    leanc s!"cc {c}" #["--plain", opt, "-DNDEBUG", "-c", c.toString, "-o", o.toString]
    return o
  let lib ← compileModule "Weights"
  let entries ← records (lib.withExtension "hpli")
  let caller ← compileModule "Runner"
  let imports ← runOk tag "nm" #["-u", caller.toString]
  for fn in ["weighFirst", "advance"] do
    let sym ← symOf entries fn kind
    must (hasLine imports (·.endsWith s!" U {sym}")) s!"{tag} Runner does not reference the {kind} entry {sym} from Weights.hpli"
  let bin := d / "run"
  linkOk #[caller, lib] bin
  for (args, code) in [([], 17), (["a", "b", "c"], 32)] do
    same { code, out := "", err := "" } (← run bin args) tag

@[expect script "{dir}", msg "^ok: TypedInterface: "]
def main (args : List String) : IO UInt32 := finish "TypedInterface" do
  let src ← absDir (← fresh args.head!)
  IO.FS.writeFile (src / "Weights.lean") r#"module

public section

structure Weights where
  scale : UInt32
  offset : UInt32

def advance (w : Weights) (args : List String) : Weights :=
  match args with
  | [] => w
  | _ :: rest => advance { w with offset := w.offset + 1 } rest

@[noinline] def weighFirst (w : Weights) (xs : @& Array UInt32) : UInt32 :=
  w.scale * xs[0]?.getD 0 + w.offset
"#
  IO.FS.writeFile (src / "Runner.lean") r#"module

import Weights

public def main (args : List String) : IO UInt32 :=
  return weighFirst (advance ⟨4, 9⟩ args) #[args.length.toUInt32 + 2, 9]
"#
  for rt in ["lean", "leaner"] do
    checkInterface src rt "same" #["-O0"]
    checkInterface src rt "worker" #["-O0", "--strict-layout"]
    checkInterface src rt "worker" #[]
  return "typed -O0 and release builds call the advertised entry under --strict with each runtime"
