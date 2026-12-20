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
  let d ← workDir top
  IO.FS.createDirAll (d / "hpli" / "tests" / "run")
  IO.FS.createDirAll (d / "tests" / "run")
  let env := #[("LEAN_PATH", some d.toString)]
  discard <| runOk "lean ElemsOpenLib" "lean" #["-o", (d / "tests" / "run" / "ElemsOpenLib.olean").toString, "-c", (d / "lib.ref.c").toString, "tests/run/ElemsOpenLib.lean"]
  discard <| runOk "lean ElemsOpenUse" "lean" #["-c", (d / "main.ref.c").toString, "tests/run/ElemsOpenUse.lean"] env
  let (lc, lexp, lnotes) ← R.parts <$> exec hplExe #["tests/run/ElemsOpenLib.lean", "-o", (d / "lib.hpl.c").toString, "--runtime", "lean", "--explain"] env
  unless lc == 0 do fail s!"ElemsOpen: hpl ElemsOpenLib exits {lc}\n{tailOf lnotes}"
  let hpli ← IO.FS.readFile (d / "lib.hpl.hpli")
  IO.FS.writeFile (d / "hpli" / "tests" / "run" / "ElemsOpenLib.hpli") hpli
  let (mc, _, me) ← R.parts <$> exec hplExe #["tests/run/ElemsOpenUse.lean", "-o", (d / "main.hpl.c").toString, "--runtime", "lean", "--hpli", (d / "hpli").toString] env
  unless mc == 0 do fail s!"ElemsOpen: hpl ElemsOpenUse exits {mc}\n{tailOf me}"
  let mainC ← IO.FS.readFile (d / "main.hpl.c")
  let rs ← records (d / "lib.hpl.hpli")
  let notes := (lexp ++ "\n" ++ lnotes).splitOn "\n"
  for fn in ["ElemsOpenLib.natArrays", "ElemsOpenLib.natParams"] do
    let sym ← symOf rs fn "refined" true
    unless sym == (← symOf rs fn "worker") do fail s!"ElemsOpen: {fn} does not share its worker"
    if fn == "ElemsOpenLib.natArrays" && !has mainC s!"= {sym}(" then
      fail s!"ElemsOpen: main does not call {sym}"
    let cases := notes.filter (·.startsWith s!"elems\t{fn}._hpl\tcases\t")
    unless cases.isEmpty do fail s!"ElemsOpen: {fn} lost a case alternative\n{"\n".intercalate cases}"
  let sum := "ElemsOpenLib.sum3._redArg"
  let sym ← symOf rs sum "refined" true
  unless sym != (← symOf rs sum "worker") && has mainC s!"= {sym}(" do
    fail s!"ElemsOpen: main does not call a distinct refined entry for {sum}"
  let fixed := notes.filter fun l =>
    l.startsWith s!"elems\t{sum}." && (has l "\tfixed\tx_0\t" || has l "\tfixed\tx_3\t")
  unless fixed.isEmpty do fail s!"ElemsOpen: the library fixed an exported array length\n{"\n".intercalate fixed}"
  let live ← liveO d
  let mut outs : Array String := #[]
  for v in ["ref", "hpl"] do
    for m in ["main", "lib"] do
      leanc s!"cc {m}.{v}" #["-O3", "-c", (d / s!"{m}.{v}.c").toString, "-o", (d / s!"{m}.{v}.o").toString]
    leanc s!"link {v}" #[(d / s!"main.{v}.o").toString, (d / s!"lib.{v}.o").toString, live, "-o", (d / v).toString]
    let (xc, xo, xe) ← R.parts <$> exec (d / v).toString #[]
    unless xc == 0 do fail s!"ElemsOpen: ElemsOpenUse {v} failed or timed out\n{tailOf xe 3}"
    outs := outs.push xo
  unless outs[0]! == outs[1]! do fail "ElemsOpen: outputs differ"
  return "the importer calls the shared worker and a distinct refined entry, with all alternatives and variable array lengths intact"

@[expect script "{dir}", msg "^ok: ElemsOpen: "]
def main (args : List String) : IO UInt32 := finish "ElemsOpen" (check args.head!)
