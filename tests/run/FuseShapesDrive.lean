import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FuseShapes: "]
def main (args : List String) : IO UInt32 := finish "FuseShapes" do
  let _ ← fresh args.head!
  let r ← okTail (← exec "tests/run/fuse-shapes/run.sh" #["--check"] #[("NOBUILD", some "1")]) "tests/run/fuse-shapes/run.sh --check"
  let some modes := (lns r.out).find? (·.startsWith "fuse-shapes-check ok modes=") | fail "no fuse-shapes-check ok line"
  return s!"tests/run/fuse-shapes/run.sh --check: {String.ofList (modes.toList.drop "fuse-shapes-check ok modes=".length)} shapes fused as in expect.tsv, outputs equal to lean's"
