import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)

def implCalls (w : FilePath) (m : String) : IO (List (String × Nat)) := do
  let mut r : List (String × Nat) := []
  for n in ← listOf w s!"{m}.hpl.part" ".c" do
    for l in (← IO.FS.readFile (w / n)).splitOn "\n" do
      let weak := l.startsWith "static " || l.startsWith "__attribute__((weak"
      let pieces := l.splitOn "hpl_c_"
      for p in pieces.drop 1 do
        let h := String.ofList (p.toList.take 16)
        if h.length == 16 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) && (String.ofList (p.toList.drop 16)).startsWith "_impl(" then
          let cur := (r.lookup h).getD 0
          r := (h, cur + (if weak then 0 else 1)) :: r.filter (·.1 != h)
  return r

def bodies (nm : String) (h : String) : Nat :=
  ((nm.splitOn "\n").filter fun l => l.endsWith s!" t hpl_c_{h}_impl").length

def check (top : FilePath) : IO String := do
  let w ← workDir top
  lean w true "lib.ref.c" "tests/run/XModLib.lean"
  for m in ["A", "B"] do lean w true s!"{m}.ref.c" s!"tests/run/XMod{m}.lean"
  lean w false "main.ref.c" "tests/run/XModAB.lean"
  for m in ["A", "B"] do hplTo w s!"tests/run/XMod{m}.lean" s!"{m}.hpl.c" #["--runtime", "lean", "--split", "2"]
  compile w #["-ffunction-sections"] (← allC w)
  let m := (w / "main.ref.o").toString
  leanc "link ref" #[m, (w / "lib.ref.o").toString, (w / "A.ref.o").toString, (w / "B.ref.o").toString, "-o", (w / "ref").toString]
  leanc "two modules' copies under --split link" (#[m, (w / "lib.ref.o").toString] ++ (← objsOf w "A.hpl") ++ (← objsOf w "B.hpl") ++ #["-Wl,--gc-sections", "-o", (w / "hpl").toString])
  unless (← binOut w "ref") == (← binOut w "hpl") do fail "outputs differ"
  IO.FS.createDirAll (w / "nm")
  for mo in ["A", "B"] do
    let srcs ← listOf w s!"{mo}.hpl.part" ".c"
    compile w #["-ffunction-sections"] srcs (outDir := some (w / "nm")) (plain := true)
    let o ← runOk s!"nm {mo}" "nm" (srcs.map fun n => (w / "nm" / (base n ++ ".o")).toString)
    IO.FS.writeFile (w / s!"{mo}.nm") o
  IO.FS.writeFile (w / "hpl.nm") (← runOk "nm hpl" "nm" #[(w / "hpl").toString])
  let a ← implCalls w "A"
  let b ← implCalls w "B"
  let both := (a.map (·.1)).filter (fun h => b.any (·.1 == h)) |>.eraseDups |>.toArray.qsort (· < ·) |>.toList
  if both.isEmpty then fail "no copy with equal text in both modules"
  let nmA ← IO.FS.readFile (w / "A.nm")
  let nmB ← IO.FS.readFile (w / "B.nm")
  let nmH ← IO.FS.readFile (w / "hpl.nm")
  let one := both.filter fun h => (a.lookup h) == some 0 && (b.lookup h) == some 0 && bodies nmA h == 1 && bodies nmB h == 1
  if one.isEmpty then fail "no copy both objects define and call only through the alias"
  let bad := one.filter fun h => bodies nmH h > 1
  unless bad.isEmpty do fail s!"copies with more than one body in the executable: {bad}"
  let kept := one.filter fun h => bodies nmH h == 1
  if kept.isEmpty then fail "no copy defined by both objects has its body in the executable"
  return s!"XModA and XModB copy {a.length} and {b.length} functions under --split 2, {both.length} with equal text (one alias); linked, output equal; {kept.length} defined by both objects and called only through the alias have one body in the executable"

@[expect script "{dir}", msg "^ok: Copies308: "]
def main (args : List String) : IO UInt32 := finish "Copies308" (check args.head!)
