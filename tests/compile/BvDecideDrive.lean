import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def onPath (b : String) : IO String := do
  for p in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    let f := System.FilePath.mk p / b
    if p != "" && (← f.pathExists) then return f.toString
  fail s!"no {b} on PATH"

@[expect script "{dir}", msg "^ok: BvDecide: "]
def main (args : List String) : IO UInt32 := finish "BvDecide" do
  let d ← fresh args.head!
  let bin := (← absDir d) / "bin"
  IO.FS.createDirAll bin
  for b in ["timeout", "lean"] do
    discard <| okTail (← exec "ln" #["-sf", (← onPath b), (bin / b).toString]) s!"ln -sf {b}"
  let r ← hplBin #["tests/compile/BvDecide.lean", "-o", (d / "x.c").toString] #[("PATH", some bin.toString)]
  must (r.code == 0) s!"bv_decide failed with no cadical on PATH (exit {r.code})\n{tailOf r.err}"
  return "bv_decide runs with no cadical on PATH"
