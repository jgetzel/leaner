import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: OneWalk: "]
def main (args : List String) : IO UInt32 := finish "OneWalk" do
  let d ← fresh args.head!
  let r ← okTail (← hplBin #["tests/compile/OneWalk.lean", "-o", (d / "x.c").toString, "-O0", "--explain"]) "hpl failed"
  let ow := "\n".intercalate ((lns r.err).filter (·.startsWith "onewalk"))
  for p in ["bump\tx[0-9]*\tT.find\\?\tT.insert\tkind=key\tdep=yes\twrite=b",
            "hbump\tx[0-9]*\tStd.DHashMap.Internal.Raw₀.Const.getD\tStd.DHashMap.Internal.Raw₀.insert\tkind=key\tdep=yes\twrite=b",
            "moveTo\tx[0-9]*\tT.find\\?\tT.insert\tkind=whole\tdep=yes\twrite=b",
            "mean\tx[0-9]*\tT.sum\tT.size\tkind=whole\tdep=no\twrite=-"] do
    must (← grepQ d s!"^onewalk\t{p}\t" r.err) s!"no record {p}\n{ow}"
  must (!(← grepQ d "^onewalk\tcopyTo\t" r.err)) "a record for two containers (copyTo)"
  return s!"{((lns r.err).filter (·.startsWith "onewalk\t")).length} records; find and write of one key, another key, two reads, none for two containers"
