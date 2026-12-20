import Harness.Test
import Harness.BorrowEntry
import Harness.OracleCacheGc
import Harness.RtTable
import Gear.Fix
import Gear.Graph
import Hpl.Front.Again
import Hpl.Front.LcnfWalk
import Hpl.Front.IrFold
import Hpl.Front.CodeKit

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--directives", f] => do
    for (k, v) in Harness.Base.directives (← IO.FS.readFile f) do IO.println s!"{k}\t{v}"
    return 0
  | ["--directive", k, f] => do
    for (k', v) in Harness.Base.directives (← IO.FS.readFile f) do if k' == k then IO.println v
    return 0
  | ["--file", n, f] => do Harness.Test.corpusLean; Harness.Test.runFile n f
  | "--rt-table" :: rest => Harness.RtTable.main rest
  | "--oracle-cache-gc" :: rest => Harness.OracleCacheGc.main rest
  | "--borrow-entry" :: rest => Harness.BorrowEntry.main rest
  | _ => do Harness.Test.corpusLean; Harness.Test.parent args
