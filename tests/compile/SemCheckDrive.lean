import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def field (l k : String) : Option Nat :=
  ((tabs l).filterMap fun f => if f.startsWith s!"{k}=" then (String.ofList (f.toList.drop (k.length + 1))).toNat? else none).getLast?

@[expect script "{dir}", msg "^ok: SemCheck: "]
def main (args : List String) : IO UInt32 := noC "SemCheck" do
  let d ← fresh args.head!
  let env := #[("LEAN_BACKTRACE", some "0")]
  let r ← checkBin #["tests/compile/SemCases.lean", "-T", "sem-check"] env
  must (r.code == 0) s!"hpl tests/compile/SemCases.lean -T sem-check exited {r.code}\n{tailOf ("\n".intercalate ((lns r.out).filter fun l => !(has l "\tuncovered\t" || has l "\tprim\t"))) 20}\n{tailOf r.err 5}"
  let sm := (lns r.out).filter (·.startsWith "semcheck\tsummary")
  let (fns, same, cases) ← match sm with
    | [s] => pure ((field s "functions").getD 0, (field s "same").getD 0, (field s "cases").getD 0)
    | _ => fail s!"not one semcheck summary line\n{sm}"
  must (fns ≥ 50 && same ≥ 250) s!"{fns} functions and {same} agreeing cases (want at least 50 and 250)\n{sm}"
  let p ← checkBin #["tests/compile/SemCases.lean", "-T", "sem-check", "-T", "plant=sem"] env
  must (p.code != 0) "-T plant=sem (a wrong Nat literal rule in Sem) passed the check"
  must (hasLine p.out (·.startsWith "semcheck\tmismatch\tSemCases.litNat\t")) s!"-T plant=sem: no mismatch record of SemCases.litNat\n{"\n".intercalate ((lns p.out).filter (·.startsWith "semcheck\tsummary"))}"
  return s!"{fns} functions, {same} cases agree with Lean ({cases} run); -T plant=sem caught ({((lns p.out).filter (·.startsWith "semcheck\tmismatch")).length} mismatch records)"
