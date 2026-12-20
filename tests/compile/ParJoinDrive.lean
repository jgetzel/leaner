import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def oracleRun (file : String) (args : Array String) : IO String := do
  let r ← checkBin (#[file, "-T", "oracle"] ++ args)
  return r.out ++ r.err

@[expect script "{dir}", msg "^ok: ParJoin: "]
def main (args : List String) : IO UInt32 := noC "ParJoin" do
  let d ← fresh args.head!
  let b ← exec "lake" #["-q", "build", "LeanerPar"]
  must (b.code == 0) s!"lake build LeanerPar\n{b.out}{b.err}"
  let t ← oracleRun "tests/compile/ParJoin.lean" #[]
  must (← grepQ d "^oracle\tsummary\t.*\tfailures=0\t.*refused=0\t" t) s!"ParJoin: the oracle did not pass:\n{"\n".intercalate ((lns t).filter fun l => !(l.startsWith "oracle\tfrag" || l.startsWith "oracle\tir"))}"
  let p ← oracleRun "tests/compile/ParJoin.lean" #["-T", "plant=join:job"]
  must (← grepQ d "^oracle\tmismatch\t[^\t]*\tHplPar\\.join\\._at_\\.joinTup\\.spec_0\tpass=join\t" p) s!"ParJoin: the oracle with -T plant=join:job did not catch the planted bug at the split:\n{"\n".intercalate ((lns p).filter fun l => !(l.startsWith "oracle\tfrag" || l.startsWith "oracle\tir"))}"
  return "the oracle compares each join's jobs with its specialisation; a bug planted in the jobs is caught at pass=join"
