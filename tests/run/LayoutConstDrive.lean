import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def check (top : FilePath) : IO String := do
  let w ← workDir top
  lean w true "lib.ref.c" "tests/run/LayoutConstLib.lean"
  lean w false "ref.c" "tests/run/LayoutConst.lean"
  hplTo w "tests/run/LayoutConst.lean" "hpl.c" #["--runtime", "lean", "-Z", s!"conv-loop={w}/conv.json"]
  for b in ["ref", "hpl"] do
    leanc s!"link {b}" #["-O3", (w / s!"{b}.c").toString, (w / "lib.ref.c").toString, "-o", (w / b).toString]
  let (c1, ro, _) ← runSplit (w / "ref") #["20000"]
  let (c2, ho, _) ← runSplit (w / "hpl") #["20000"]
  unless c1 == 0 && c2 == 0 && ro == ho do fail "outputs differ"
  let hc := lns (← IO.FS.readFile (w / "hpl.c"))
  for g in ["table", "zero"] do
    unless hc.any (fun l => match l.splitOn s!"LayoutConstLib_{g}" with
      | _ :: rest :: _ => has rest "_hpl__conv"
      | _ => false) do fail s!"no once converting LayoutConstLib.{g}"
  if ← (w / "conv.json").pathExists then
    let bad := (lns (← IO.FS.readFile (w / "conv.json"))).filter (has · "LayoutConstLib")
    unless bad.isEmpty do fail s!"a constant is still converted inside the loop:\n{"\n".intercalate bad}"
  return "LayoutConstLib.table and .zero converted once each, no conv-loop record; output equal to Lean's"

@[expect script "{dir}", msg "^ok: LayoutConst: "]
def main (args : List String) : IO UInt32 := finish "LayoutConst" (check args.head!)
