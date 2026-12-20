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
  let o ← runOk "tests/run/fgame/run.sh" "tests/run/fgame/run.sh" #["--json", "300", "400"]
  let hand := (lns o).filter (has · "\"variant\":\"hand\",\"backend\":\"hpl\"")
  if hand.isEmpty then fail "no hand/hpl record"
  for l in hand do
    if let some r := afterKey l "\"allocs_max\":" then
      if leadNat r > 0 then fail s!"hand-shaped hpl allocs/step max {leadNat r}"
  return "hand-shaped and natural, hpl and Lean's backend: equal results; hand-shaped leaner: 0 allocations per step"

@[expect script "{dir}", msg "^ok: fgame: "]
def main (args : List String) : IO UInt32 := finish "fgame" (check args.head!)
