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
  leanc "cc probe" #["-c", "tests/run/thp.c", "-o", (w / "p.o").toString]
  hplTo w "tests/run/Thp.lean" "t.c" #["--runtime", "lean", "--decl", "main"]
  compile w #[] #["t.c"]
  linkObjs "link t" w ["t.o", "p.o"] "t"
  let free : Nat := (lns (← IO.FS.readFile "/proc/buddyinfo")).foldl (fun acc l =>
    let fs := (l.splitOn " ").filter (· ≠ "")
    acc + (fs.zipIdx.foldl (fun s (f, i) => if i + 1 ≥ 14 then s + f.toNat! * 2 ^ (i + 1 - 14) else s) 0)) 0
  let (c, o) ← R.merged <$> exec (w / "t").toString #[]
  unless c == 0 do fail s!"the probe fails: {o}"
  let got := o.trimAscii.toString
  let want := if free ≥ 512 then "3" else if free ≥ 2 then "2" else "0"
  unless got == want || (256 ≤ free && free < 1024 && !got.isEmpty) do
    fail s!"allow_thp is '{got}' with {free} free 2 MB blocks (expected {want}: allow_thp + 2 when a block is in a huge-page range; Hpl/Driver/Driver/Compile.lean thp parses /proc/buddyinfo)"
  return s!"allow_thp {got} with {free} free 2 MB blocks"

@[expect script "{dir}", msg "^ok: Thp: "]
def main (args : List String) : IO UInt32 := finish "Thp" (check args.head!)
