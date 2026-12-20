import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FuzzAnnot: "]
def main (args : List String) : IO UInt32 := finish "FuzzAnnot" do
  let d ← fresh args.head!
  let r ← exec "tests/fuzz/fuzz-annot.sh" #["25", "1", "3"]
  let l := (((lns r.out).filter (· != "")).getLast?).getD ""
  must (r.code == 0 && (← grepQ d "fuzz.sh exit 0\\).* 0 failed$" l)) s!"tests/fuzz/fuzz-annot.sh 25 1 3 exited {r.code}\n{tailOf r.both}"
  return s!"tests/fuzz/fuzz-annot.sh: {l}"
