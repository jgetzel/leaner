import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def rcRejected (t : String) : Bool := has t "reason=rc check"

def oracle (file : String) (args : Array String) : IO String := do
  return (← checkBin (#[file, "-T", "oracle"] ++ args)).both

@[expect script "{dir}", msg "^ok: Own: "]
def main (args : List String) : IO UInt32 := noC "Own" do
  let d ← fresh args.head!
  let own ← oracle "tests/compile/JpBorrow.lean" #["-T", "cases=0"]
  must (hasLine own (·.startsWith "oracle\tsummary\t")) s!"no summary for tests/compile/JpBorrow.lean\n{tailOf own 3}"
  must (!rcRejected own) s!"tests/compile/JpBorrow.lean rejected\n{"\n".intercalate ((lns own).filter rcRejected)}"
  let jl ← oracle "tests/compile/OwnJpLent.lean" #["-T", "cases=2"]
  must ((← grepQ d "^oracle\tsummary\t.*\tfailures=0\t" jl) && !rcRejected jl) s!"tests/compile/OwnJpLent.lean rejected or a stage differs\n{tailOf jl 5}"
  for p in ["rc:dec", "rc:borrow"] do
    let t ← oracle "tests/compile/Kjp.lean" #["-T", "cases=0", "-T", s!"plant={p}"]
    must (← grepQ d "^oracle\tbug\t[^[:space:]]+\t[^[:space:]]+\tpass=rc\treason=rc check: .*x_[0-9]" t) s!"-T plant={p} not rejected statically\n{tailOf t 5}"
  let nf ← grepN d "^oracle\tfrag\t[^[:space:]]+\t[^[:space:]]+\tpass=[^[:space:]]+\treason=." own
  must (← grepQ d s!"^oracle\tsummary\t.*\toutside_frag={nf}\tinside_frag=[0-9]+$" own) s!"{nf} frag records, not the summary's outside_frag"
  discard <| okTail (← exec "lake" #["env", "lean", "tests/compile/OwnReuseIr.lean"]) "tests/compile/OwnReuseIr.lean"
  discard <| okTail (← exec "lake" #["env", "lean", "tests/compile/ImplySeedIr.lean"]) "tests/compile/ImplySeedIr.lean (RcCheck.seeds)"
  discard <| okTail (← exec "lake" #["env", "lean", "tests/compile/JpContractIr.lean"]) "tests/compile/JpContractIr.lean"
  let ru ← oracle "tests/compile/Reuse.lean" #["-T", "cases=0"]
  must (!rcRejected ru) s!"tests/compile/Reuse.lean rejected\n{"\n".intercalate ((lns ru).filter rcRejected)}"
  let nl ← grepN d "^oracle\tlin\t" ru
  must (← grepQ d s!"^oracle\tsummary\t.*\treuse_fns=[1-9][0-9]*\toutside_lin={nl}\t" ru) s!"{nl} lin records on tests/compile/Reuse.lean, not the summary's outside_lin, or no function with reuse"
  return s!"tests/compile/JpBorrow.lean clean; an extra dec and a derived borrow read after its parent's release (planted after rc) rejected; {nf} functions outside P5's fragment; the token misuses rejected, a seeded bound's dropped counts accepted (ImplySeedIr), tests/compile/Reuse.lean accepted ({nl} functions with reuse outside Lin)"
