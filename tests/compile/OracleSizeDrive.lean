import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: OracleSize: "]
def main (args : List String) : IO UInt32 := noC "OracleSize" do
  let d ← fresh args.head!
  let r ← checkBin #["tests/compile/OracleSize.lean", "-T", "oracle", "-T", "cases=16"]
  must (r.code == 0) s!"oracle (INTERNAL PANIC or exit 137: a size an input set was built), exit {r.code}\n{String.ofList ((tailOf r.both 3).toList.take 1800)}"
  must (← grepQ d "^oracle\tsummary\t.*\tfunctions=7\t.*\tfailures=0\t.*\tout_of_fuel=[1-9]" r.both) "the oracle's summary is not 7 functions, 0 failures, some out of fuel"
  return "sizes set by generated inputs run out of fuel, not out of memory"
