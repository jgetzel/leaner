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
  let d ← workDir top
  let (_, bin) ← Harness.Drive.build d "hpl" "tests/compile/FuseByShape.lean"
  let (pc, _) ← R.merged <$> exec "perf" #["stat", "-x,", "-e", "instructions:u", "true"]
  if pc != 0 then
    return "instructions (library/user/loop, N=10000 x 100): not measured, no perf counters here"
  let ins (a : String) : IO Int := do
    let (ec, _, e) ← R.parts <$> exec "perf" #["stat", "-x,", "-e", "instructions:u", bin.toString, a, "10000", "100"]
    unless ec == 0 do fail s!"FuseByShape {a} exits {ec}\n{tailOf e}"
    let some l := (e.splitOn "\n").find? (has · "instructions") | fail s!"perf: no instructions line for {a}\n{tailOf e}"
    let some n := (l.splitOn ",").head!.toInt? | fail s!"perf: no count for {a}: {l}"
    return n
  let b ← ins "none"
  let mut line := ""
  for s in ["zip", "fm", "ap", "fl"] do
    let l := (← ins s!"{s}Lib") - b
    let u := (← ins s!"{s}User") - b
    let p := (← ins s!"{s}Loop") - b
    line := line ++ s!" {s}={l}/{u}/{p}"
    for x in [l, u] do
      unless (((x - p).natAbs * 100 : Nat) : Int) ≤ p do
        fail s!"FuseByShape: {s}: library/user/loop instructions {l}/{u}/{p} are not within 1% of the loop"
  return s!"instructions (library/user/loop, N=10000 x 100):{line}"

@[expect script "{dir}", msg "^ok: FuseByShapePerf: "]
def main (args : List String) : IO UInt32 := finish "FuseByShapePerf" (check args.head!)
