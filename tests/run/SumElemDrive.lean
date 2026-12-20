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
  lean w false "ref.c" "tests/run/SumElem.lean"
  hplTo w "tests/run/SumElem.lean" "hpl.c" #["--runtime", "lean"]
  for b in ["ref", "hpl"] do
    leanc s!"link {b}" #["-O3", (w / s!"{b}.c").toString, "-o", (w / b).toString]
  let (c1, ro, re) ← runSplit (w / "ref") #[]
  let (c2, ho, he) ← runSplit (w / "hpl") #[]
  unless c1 == c2 && ro == ho && re == he do fail "outputs differ"
  let src := lns (← IO.FS.readFile "tests/run/SumElem.lean")
  let kept := src.filter fun l => !(l.startsWith "def show1 : " || l == "  show1")
  unless kept.length + 2 == src.length do fail "the copy without show1 did not drop exactly its definition and its call"
  IO.FS.writeFile (w / "SumElem.lean") ("\n".intercalate kept)
  discard <| runOk "hpl frames" hplExe #[(w / "SumElem.lean").toString, "-o", (w / "frames.c").toString, "--runtime", "lean"]
  leanc "cc count" #["-O2", "-c", "tests/Harness/game/cascade.c", "-o", (w / "count.o").toString]
  leanc "link frames" #["-O3", (w / "frames.c").toString, (w / "count.o").toString, "-Wl,--wrap=lean_dec_ref_cold", "-Wl,--wrap=mi_free", "-Wl,--wrap=lean_alloc_object", "-Wl,--wrap=lean_alloc_small_object_core", "-Wl,--wrap=lean_io_mono_nanos_now", "-o", (w / "frames").toString]
  let (_, _, fe) ← runSplit (w / "frames") #[]
  let fr := (lns fe).filter (·.startsWith "game frame")
  let bad := fr.filter fun l => (l.splitOn " ").any fun f => f.startsWith "allocs=" && ((f.drop 7).toNat?.getD 0) > 1
  unless fr.length ≥ 18 && bad.isEmpty do fail s!"a step of map over Array E1/E2 allocates (frames below): the array is not contiguous\n{"\n".intercalate fr}"
  return "Array of structures with a Kind/Option UInt32 field contiguous, map steps allocate nothing per entity; output equal to Lean's"

@[expect script "{dir}", msg "^ok: SumElem: "]
def main (args : List String) : IO UInt32 := finish "SumElem" (check args.head!)
