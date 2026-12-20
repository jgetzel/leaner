import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def fileSize (p : FilePath) : IO Nat := return (← p.metadata).byteSize.toNat

def nmHas (w : FilePath) (exe : String) (names : List String) : IO Bool := do
  let o ← runOk s!"nm {exe}" "nm" #[(w / exe).toString]
  return (lns o).any fun l => names.any fun n => l.endsWith s!" T {n}"

def check (top : FilePath) : IO String := do
  let w ← workDir top
  for m in ["A", "M"] do lean w true s!"{m}.ref.c" s!"tests/run/RtInitOwn{m}.lean"
  lean w false "main.ref.c" "tests/run/RtInitOwn.lean"
  for m in ["A", "M"] do hplTo w s!"tests/run/RtInitOwn{m}.lean" s!"{m}.hpl.c" #["--runtime", "lean"]
  hplTo w "tests/run/RtInitOwn.lean" "main.hpl.c" #["--runtime", "lean"]
  let mainC ← IO.FS.readFile (w / "main.hpl.c")
  let mutC := "\n".intercalate (delMatching (lns mainC) "res = initialize_tests_run_RtInitOwnA(builtin);" 2)
  if mutC == mainC then fail "the mutant removed nothing"
  IO.FS.writeFile (w / "mut.c") mutC
  compile w #[] (← allC w)
  linkObjs "link ref" w ["A.ref.o", "M.ref.o", "main.ref.o"] "ref"
  linkObjs "link hpl" w ["A.hpl.o", "M.hpl.o", "main.hpl.o"] "hpl"
  linkObjs "link mut" w ["A.hpl.o", "M.hpl.o", "mut.o"] "mut"
  let (_, refOut) ← runArgs (w / "ref") #["30"]
  let (hc, hplOut) ← runArgs (w / "hpl") #["30"]
  unless hc == 0 && hplOut == refOut do fail s!"outputs differ (Lean: {refOut.trimAscii}, leaner: {hplOut.trimAscii})"
  let (mc, mutOut) ← runArgs (w / "mut") #["30"]
  if mc == 0 && mutOut == refOut then fail "the output does not depend on the plain import's initialiser"
  let ml := lns mainC
  let initLines := ["res = initialize_Init(builtin);", "res = runtime_initialize_Init(builtin);", "res = initialize_Std_Data_HashMap(builtin);", "res = runtime_initialize_Std_Data_HashMap(builtin);"]
  unless ml.contains "res = initialize_tests_run_RtInitOwnA(builtin);" && ml.contains "res = runtime_initialize_tests_run_RtInitOwnM(builtin);" && !ml.any initLines.contains do
    fail "the main file's initialiser does not cut Init and Std, call the plain import's initialize_ and the module's runtime_initialize_"
  let mc ← IO.FS.readFile (w / "M.hpl.c")
  let mls := lns mc
  let rt := match mls.dropWhile (· != "LEAN_EXPORT lean_object* runtime_initialize_tests_run_RtInitOwnM(uint8_t builtin) {") with
    | h :: r => h :: (r.takeWhile (fun (l : String) => !l.startsWith "LEAN_EXPORT ")) ++ (r.dropWhile (fun (l : String) => !l.startsWith "LEAN_EXPORT ")).take 1
    | [] => []
  unless !rt.any (fun l => l == "res = runtime_initialize_Init(builtin);" || l == "res = runtime_initialize_Std_Data_HashMap(builtin);") && mls.contains "res = initialize_Std_Data_HashMap(builtin);" do
    fail "the module's run-time initialiser calls Init or Std, or its full initialiser lost Lean's calls"
  if ← nmHas w "hpl" ["initialize_Init", "runtime_initialize_Std_Data_HashMap", "initialize_Std_Data_HashMap"] then fail "the executable links Init's full or Std's initialiser"
  unless (← fileSize (w / "hpl")) * 4 < (← fileSize (w / "ref")) * 3 do fail "the executable is not under 3/4 of Lean's"
  return "run-time initializers over a plain and a module import (Init and Std not called, no initialize_Init linked), mutant fails"

@[expect script "{dir}", msg "^ok: RtInitOwn: "]
def main (args : List String) : IO UInt32 := finish "RtInitOwn" (check args.head!)
