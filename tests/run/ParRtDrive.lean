import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: ParRt: "]
def main (args : List String) : IO UInt32 := finish "ParRt" do
  let d ← fresh args.head!
  let b ← exec "lake" #["-q", "build", "LeanerPar"]
  must (b.code == 0) s!"lake build LeanerPar\n{b.out}{b.err}"
  let rep ← hplOk d "rep" "tests/run/Par.lean" #["--report", "--only", "fn"]
  let rl := "\n".intercalate ((lns rep.text).filter fun l => l.startsWith "tests/run/Par.lean:? fn HplRt.Par.")
  for f in ["fork", "join", "wait", "work", "take", "runJob", "finish", "limit", "wake", "lockSpin", "lockSlow"] do
    must (← grepQ d s!"^.* fn HplRt\\.Par\\.{f} loop=[a-z]* alloc=0 box=0 unbox=0 inc=0 dec=0 uniq=0 bounds=0 bignum=0 lean-call=0 call=[0-9]* reset=0 free=0 conv=0 heap-allocs=0$" rl) s!"ParRt: HplRt.Par.{f} has a count operation, an allocation or a call into Lean's code, or is not compiled:\n{rl}"
  for th in [1, 2] do
    let r ← checkBin (#["tests/run/ParRt.lean"] ++ oracleMainArgs #["-T", s!"oracle-threads={th}"])
    let records := lns r.both
    let mains := records.filter (·.startsWith "oracle\tmain\t")
    let summary := (records.find? (·.startsWith "oracle\tsummary\t")).getD ""
    let stages := oracleStages summary
    let clean := ["failures", "unattributed", "refused", "out_of_fuel"].all fun k => oracleField k summary == "0"
    unless r.code == 0 && clean && stages.length ≥ 30 && mains.map (oracleField "stage") == stages do
      let issues := records.filter fun l => ["bug", "refused", "unattributed", "mismatch", "leak"].any fun k => l.startsWith s!"oracle\t{k}\t"
      fail s!"ParRt: oracle-threads={th} exit {r.code}, {mains.length} main stages\n{"\n".intercalate (issues.take 3)}\n{tailOf r.both 4}"
    let dropped := if th == 1 then "done" else "queued"
    let order := if th == 1 then "1 2 3 4 5 6 7 0 10 100 101 11 102 103 20 21" else "0 7 6 5 4 3 2 1 11 103 102 10 101 100 20"
    let want := "\\n".intercalate ["loop: 1 10 37 82 145 226 325 442", "nested: 502 564",
      s!"detach: 26 dropped={dropped}", s!"order: {order}", "queue empty=true", ""]
    if let some bad := mains.find? (fun l => oracleField "out" l != want || has (oracleField "result" l) " panics=") then
      fail s!"ParRt: results or schedule differ at oracle-threads={th}, expected {want}\n{bad}"
  return "HplRt.Par's C has no count operation and no allocation (11 functions); its Lean in the interpreter at limits 1 and 2: results equal, every job at its fork / at its join"
