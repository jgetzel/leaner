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
  let o ← runOk "tests/ffi/game2/run.sh" "tests/ffi/game2/run.sh" #["--json", "300", "40"] #[("RUNS", some "1")]
  for l in (lns o).filter (has · "\"lang\":\"hpl\"") do
    if let some r := afterKey l "\"allocs_per_frame_max\":" then
      if leadNat r > 301 then fail s!"hpl allocs/frame {leadNat r}"
  return "C host + hpl update_cb, checksum equal to Lean's backend"

@[expect script "{dir}", msg "^ok: game2: "]
def main (args : List String) : IO UInt32 := finish "game2" (check args.head!)
