import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: InPlace: "]
def main (args : List String) : IO UInt32 := finish "InPlace" do
  let d ← fresh args.head!
  let r ← okTail (← exec "tests/run/inplace/run.sh" #["--check"] #[("NOBUILD", some "1")]) "tests/run/inplace/run.sh --check"
  let some modes := (lns r.out).find? (·.startsWith "inplace-check ok modes=") | fail "no inplace-check ok line"
  let m ← okTail (← hplBin #["tests/run/inplace/InPlace.lean", "--report", "--only", "miss"]) "hpl tests/run/inplace/InPlace.lean --all --report --only miss"
  for f in ["runHFind", "runHRec", "runTFind"] do
    let n ← grepN d s!"miss .*\\.{f}\\.[^ ]* shape inplace.find-then-insert" m.out
    must (n == 1) s!"not one inplace.find-then-insert record for {f} ({n})"
  for f in ["runHModify", "runHErase", "runElem"] do
    let n ← grepN d s!"miss .*\\.{f}\\.[^ ]* shape inplace.find-then-insert" m.out
    must (n == 0) s!"an inplace.find-then-insert record for {f}"
  return s!"tests/run/inplace/run.sh --check: {String.ofList (modes.toList.drop "inplace-check ok modes=".length)} shapes as in expect.tsv; one find-then-insert record each for runHFind, runHRec, runTFind, none for runHModify, runHErase, runElem"
