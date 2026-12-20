import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def check (top : FilePath) : IO String := do
  let w ← workDir top
  lean w true "lib.c" "tests/run/ProjWriteLib.lean"
  lean w true "mid.ref.c" "tests/run/ProjWriteMid.lean"
  lean w false "main.c" "tests/run/ProjWrite.lean"
  hplTo w "tests/run/ProjWriteMid.lean" "mid.hpl.c" #["--runtime", "lean", "-Z", "no-unbox"]
  leanc "cc cnt" #["-c", "tests/run/recupd.c", "-o", (w / "cnt.o").toString]
  compile w #[] #["lib.c", "main.c", "mid.ref.c", "mid.hpl.c"]
  let mut outs : Array (String × String × String) := #[]
  for v in ["ref", "hpl"] do
    leanc s!"link {v}" #[(w / "main.o").toString, (w / s!"mid.{v}.o").toString, (w / "lib.o").toString, (w / "cnt.o").toString, "-Wl,--wrap=lean_alloc_small_object_core", "-Wl,--wrap=mi_malloc", "-o", (w / v).toString]
    let (c, o, e) ← runSplit (w / v) #[]
    unless c == 0 do fail s!"{v} failed or timed out"
    outs := outs.push (v, o, e)
  let out (v : String) := ((outs.find? (·.1 == v)).map (·.2.1)).getD ""
  unless out "ref" == out "hpl" do fail "outputs differ"
  unless (lns (← IO.FS.readFile (w / "mid.hpl.c"))).any (fun l => l.startsWith "LEAN_EXPORT " && has l "PwLog_ins___hpl__lib") do fail "no exported copy of PwLog.ins (the test no longer reaches)"
  let bytes (v : String) (n : String) : Option Nat :=
    ((outs.find? (·.1 == v)).bind fun (_, _, e) => (lns e).findSome? fun l => if l.startsWith s!"bytes {n} " then (l.drop s!"bytes {n} ".length).toNat? else none)
  let some r := bytes "ref" "10000" | fail "no bytes lines"
  let some h := bytes "hpl" "10000" | fail "no bytes lines"
  let some h1 := bytes "hpl" "1000" | fail "no bytes lines"
  unless h ≤ 10 * r && h1 > 0 && h ≤ 20 * h1 do fail s!"the writes copy (bytes for 1000 and 10000 writes: hpl {h1} {h}, Lean {r})"
  return s!"a field of a parameter written in place does not copy: bytes for 1000/10000 writes hpl {h1}/{h} (Lean {r} at 10000)"

@[expect script "{dir}", msg "^ok: ProjWrite: "]
def main (args : List String) : IO UInt32 := finish "ProjWrite" (check args.head!)
