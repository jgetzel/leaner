import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: Seeds: "]
def main (args : List String) : IO UInt32 := finish "Seeds" do
  let _ ← fresh args.head!
  let table := "tests/fuzz/fuzz-seeds.tsv"
  let rows := ((lns (← IO.FS.readFile table)).filter (· != "")).length
  let r ← exec "tests/fuzz/fuzz.sh" #["--table", table] (limit := some (← fileLimit))
  let output := lns r.out
  let good := (output.filter (has · " ok (")).length
  unless r.code == 0 && good == rows do
    let failures := output.filter (has · " FAIL expected ")
    let report := if failures.isEmpty then tailOf r.out 10 else "\n".intercalate (failures.take 10)
    fail s!"tests/fuzz/fuzz.sh --table exited {r.code}, {good} of {rows} seeds matched their table outcome\n{tailOf r.err 8}\n{report}"
  return s!"{rows} seed files matched their table outcome"
