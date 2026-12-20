import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def lockRowWorker (c : String) : Bool :=
  let ps := c.splitOn "hpl_l_lockRow__"
  (ps.zip ps.tail).any fun (pre, post) =>
    let r := pre.toList.reverse
    r.head? == some ' ' && (r.tail.dropWhile Char.isDigit).take 5 == "s_lph".toList &&
      ((post.toList.dropWhile isHex).take 6) == "(hpl_s".toList

def check (top : FilePath) : IO String := do
  let x ← workDir top
  lean x true "lib.ref.c" "tests/run/CloStructLib.lean"
  hplTo x "tests/run/CloStructLib.lean" "lib.hpl.c" #["--runtime", "lean"]
  IO.FS.writeFile (x / "tests" / "run" / "CloStructLib.hpli") (← IO.FS.readFile (x / "lib.hpl.hpli"))
  lean x true "mid.ref.c" "tests/run/CloStruct.lean"
  hplTo x "tests/run/CloStruct.lean" "mid.hpl.c" #["--runtime", "lean"]
  lean x false "main.c" "tests/run/CloStructMain.lean"
  for f in ["lib.ref", "lib.hpl", "mid.ref", "mid.hpl", "main"] do
    try compile x #["-O2"] #[s!"{f}.c"]
    catch e => fail s!"{f}.c does not compile (a closure stub passes Lean's pointer to a by-value struct parameter)\n{e}"
  let o (n : String) := (x / n).toString
  linkRun x "link ref" #[o "main.o", o "mid.ref.o", o "lib.ref.o"] "ref"
  linkRun x "link hpl" #[o "main.o", o "mid.hpl.o", o "lib.hpl.o"] "hpl"
  let (_, a, _) ← R.parts <$> exec (x / "ref").toString #["1", "2"]
  let (_, b, _) ← R.parts <$> exec (x / "hpl").toString #["1", "2"]
  unless a == b do fail "outputs differ"
  unless lockRowWorker (← IO.FS.readFile (x / "mid.hpl.c")) do fail "lockRow's worker is not linked (the test needs another shape)"
  return "a closure over another module's function with a by-value struct parameter compiles, output equal"

@[expect script "{dir}", msg "^ok: CloStruct: "]
def main (args : List String) : IO UInt32 := finish "CloStruct" (check args.head!)
