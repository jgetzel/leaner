import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: LowOpt: "]
def main (args : List String) : IO UInt32 := finish "LowOpt" do
  let _ ← fresh args.head!
  let r ← exec "tests/reject/lowopt.sh" #[]
  let l := (((lns r.out).filter (· != "")).getLast?).getD ""
  must (r.code == 0) s!"tests/reject/lowopt.sh exited {r.code}\n{tailOf r.both}"
  return s!"tests/reject/lowopt.sh: {l}"
