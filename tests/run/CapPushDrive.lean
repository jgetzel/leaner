import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)

def check (top : FilePath) : IO String := do
  let w ← workDir top
  leanc "cc" #["-O1", "tests/run/cap_push.c", "-o", (w / "cap_push").toString]
  let (c, o) ← R.merged <$> exec (w / "cap_push").toString #[]
  unless c == 0 do fail s!"a runtime push returned an array of less capacity than its argument's\n{o}"
  return s!"{o.trimAscii}"

@[expect script "{dir}", msg "^ok: CapPush: "]
def main (args : List String) : IO UInt32 := finish "CapPush" (check args.head!)
