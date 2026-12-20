import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def bugs (t : String) : List String :=
  (lns t).filter fun l => ["oracle\tmismatch\t", "oracle\tbug\t", "oracle\tleak\t"].any fun p => l.startsWith p

@[expect script "{dir}", msg "^ok: Oracle: "]
def main (args : List String) : IO UInt32 := noC "Oracle" do
  let d ← fresh args.head!
  discard <| okTail (← exec "lake" #["-q", "build", "hpl-fuzz"]) "lake build hpl-fuzz"
  let g ← okTail (← exec ".lake/build/bin/hpl-fuzz" #["batch", "6", "5", "stress"]) "hpl-fuzz batch 6 5 stress"
  let f := (d / "oracle.lean").toString
  IO.FS.writeFile f g.out
  let base ← checkBin #[f, "-T", "oracle"]
  unless base.code == 0 do
    fail s!"a stage differs from the one before it (exit {base.code})\n{"\n".intercalate ((bugs base.both).take 5)}\n{tailOf base.both 5}"
  let p ← checkBin #[f, "-T", "oracle", "-T", "plant=narrow"]
  let pb := bugs p.both
  let wrong := pb.filter (!has · "\tpass=narrow\t")
  unless p.code == 1 && !pb.isEmpty && wrong.isEmpty do
    fail s!"expected the planted bug at narrow (exit {p.code}, {pb.length} records, {wrong.length} at other passes)\n{"\n".intercalate (wrong.take 5)}\n{tailOf p.both 5}"
  let lp ← checkBin #[f, "-T", "oracle", "-T", "plant=narrow:loop", "-T", "steps=20000"]
  unless lp.code == 1 && (← grepQ d "^oracle\tbug\t.*\tpass=narrow\t.*fuel exhausted in [^[:space:]]+ at stage narrow" lp.both) do
    fail s!"expected the planted loop to exhaust fuel at narrow (exit {lp.code})\n{"\n".intercalate ((bugs lp.both).take 5)}\n{tailOf lp.both 5}"
  let t ← exec "bash" #["-c", ". tests/Harness/tmo.sh; tmo sleep 5"] #[("STEP_TIMEOUT", some "1")]
  let m := t.out ++ t.err
  must (t.code == 1 && (m == "FAIL: sleep 5: timed out after 1s" || m == "FAIL: sleep 5: timed out after 1s\n")) s!"tmo: rc={t.code} msg={m}"
  let sm := ((lns base.both).filter (·.startsWith "oracle\tsummary")).getD 0 ""
  return s!"{sm}; planted narrow bug: {pb.length} records, all pass=narrow; planted loop reported as fuel exhausted at stage narrow; tmo names the step that timed out"
