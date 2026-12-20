import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def allNoRefuse (d : FilePath) (mi : String) (name : String) : IO Unit := do
  lean d false "ref.c" s!"tests/reject/{name}.lean"
  leanc "cc ref" #["-O3", "-c", (d / "ref.c").toString, "-o", (d / "ref.o").toString]
  leanc "link ref" #[(d / "ref.o").toString, mi, "-o", (d / "ref").toString]
  let (hc0, _, he0) ← R.parts <$> exec hplExe #[s!"tests/reject/{name}.lean", "-o", (d / "hpl.c").toString]
  unless hc0 == 0 do fail s!"{name}: hpl exits {hc0}\n{tailOf he0}"
  leanc "cc hpl" #["-O3", "-c", (d / "hpl.c").toString, "-o", (d / "hpl.o").toString]
  leanc "link hpl" #[(d / "hpl.o").toString, mi, "-o", (d / "hpl").toString]
  let (_, a, _) ← R.parts <$> exec (d / "ref").toString #[]
  let (_, b, _) ← R.parts <$> exec (d / "hpl").toString #[]
  unless a == b do fail s!"{name}: output differs"
  IO.println s!"ok: {name}: hpl compiles the whole module, {(b.splitOn "\n").length - 1} lines equal"

def check (top : FilePath) : IO String := do
  let w ← workDir top
  let mi := (← leanLib) ++ "/libmimalloc_paranoid.a"
  for name in ["FromJson", "SharedEmpty", "Gaps", "Thunks"] do
    let d ← workDir (w / "All" / name)
    allNoRefuse d mi name
  let (c, o, e) ← R.parts <$> exec hplExe #["tests/reject/Reject.lean", "-o", (w / "rej.c").toString]
  if c == 0 then fail "hpl accepted tests/reject/Reject.lean, whose papTok it cannot compile"
  unless ((o ++ e).splitOn "\n").any (fun l => l.startsWith "tests/reject/Reject.lean:" && has l ": papTok: ") do fail s!"papTok not listed with its position\n{tailOf (o ++ e)}"
  unless has (o ++ e) "1 function(s) hpl cannot compile; nothing written" do fail s!"no count of the refused functions\n{tailOf (o ++ e)}"
  if ← (w / "rej.c").pathExists then fail "hpl wrote C for a module it refuses"
  return "Reject.lean's refusal listed with its position and counted; nothing written"

@[expect script "{dir}", msg "^ok: All: "]
def main (args : List String) : IO UInt32 := finish "All" (check args.head!)
