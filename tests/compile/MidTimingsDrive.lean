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
  for f in ["tests/compile/Tuple.lean", "tests/shared/Closure.lean", "tests/compile/Narrow.lean", "tests/compile/FuseByShape.lean", "tests/corpus/lean/Sha256.lean"] do
    let src ← stageSrc w f
    let b := (w / ((f.splitOn "/").getLast!.dropEnd 5).toString).toString
    let (c1, o1, e1) ← R.parts <$> exec hplExe #[src, "-o", s!"{b}.c"]
    unless c1 == 0 do fail s!"{f}\n{tailOf (o1 ++ e1)}"
    let (c2, o2, e2) ← R.parts <$> exec hplExe #[src, "-o", s!"{b}.t.c", "-Z", "timings"]
    unless c2 == 0 do fail s!"{f} -Z timings\n{tailOf (o2 ++ e2)}"
    unless (← IO.FS.readFile s!"{b}.c") == (← IO.FS.readFile s!"{b}.t.c") && ((o2.splitOn "\n").filter (!·.startsWith "time")) == o1.splitOn "\n" do
      fail s!"{f}: the C or stdout under -Z timings differs from the run without"
    let tl := e2.splitOn "\n"
    let timed (n : String) := tl.any fun l => match tabs l with | ["time", p, v] => p == n && !v.isEmpty && v.all Char.isDigit | _ => false
    unless timed "inline" && timed "emit" do fail s!"{f}: no per-pass time lines (inline, emit) under -Z timings"
  return "5 files: the C and stdout under -Z timings equal to the run without, with per-pass time lines"

@[expect script "{dir}", msg "^ok: MidTimings: "]
def main (args : List String) : IO UInt32 := finish "MidTimings" (check args.head!)
