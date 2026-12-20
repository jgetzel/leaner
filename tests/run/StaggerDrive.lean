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
  leanc "cc probe" #["-c", "tests/run/stagger.c", "-o", (w / "p.o").toString]
  let mut got : Array String := #[]
  for v in ["on", "off"] do
    hplTo w "tests/run/Stagger.lean" s!"{v}.c" (#["--runtime", "lean", "--decl", "main"] ++ (if v == "off" then #["-Z", "disable=stagger"] else #[]))
    compile w #[] #[s!"{v}.c"]
    linkObjs s!"link {v}" w [s!"{v}.o", "p.o"] v
    let (c, o) ← R.merged <$> exec (w / v).toString #[]
    unless c == 0 do fail s!"{v} fails: {o}"
    got := got.push o.trimAscii.toString
  unless got[0]! == "22" && got[1]! == "0" do
    fail s!"a 1024-byte block lies {got[0]!}K into its page (expected 22), {got[1]!}K with -Z disable=stagger (expected 0); did mimalloc's size classes or page start change? (Hpl/Driver/Driver/Compile.lean stagger)"
  return "main offsets mimalloc's size classes (1024-byte class at 22K), -Z disable=stagger"

@[expect script "{dir}", msg "^ok: Stagger: "]
def main (args : List String) : IO UInt32 := finish "Stagger" (check args.head!)
