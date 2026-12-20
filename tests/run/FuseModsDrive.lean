import Lean
import Lean.Compiler.NameMangling
import Harness.Base
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base
open Harness.Drive (base listOf objsOf allC compile lean hplTo binOut workDir finish leanc defLine)
open Harness.Checks (records)

private def fusedWorker (ls : List String) (caller owner : String) : Option String := do
  let body := ((ls.dropWhile (· != s!"/* hpl: {caller} */")).drop 1).takeWhile (!·.startsWith "/* hpl: ")
  body.findSome? fun line => do
    let call ← (line.dropPrefix? "return ").orElse fun _ => line.dropPrefix? "HPL_MUSTTAIL return "
    let sym := (call.takeWhile wordCh).toString
    guard ((call.drop sym.length).startsWith "(")
    guard (sym.endsWith owner || sym.endsWith (owner ++ "___hpl_u"))
    guard ((ls.zip (ls.drop 1)).any fun (marker, definition) =>
      marker.startsWith "/* hpl: Array.ofFn.go._redArg." && has marker "._hpl_fuse_" &&
      definition.startsWith "static " && defLine sym definition)
    return sym

def symsOf (objs : Array String) : IO (List String) := do
  let (c, o) ← R.merged <$> exec "nm" (#["-g", "--defined-only"] ++ objs)
  unless c == 0 do fail s!"nm: {tailOf o}"
  let ls := (o.splitOn "\n").filterMap fun l =>
    match l.splitOn " " with
    | [_, k, n] => if k.length == 1 && "TDBR".contains k.toList.head! then some n else none
    | _ => none
  return ls.eraseDups.toArray.qsort (· < ·) |>.toList

def check (top : FilePath) : IO String := do
  let w ← workDir top
  for m in ["A", "B"] do lean w true s!"{m}.ref.c" s!"tests/run/FuseMod{m}.lean"
  lean w false "main.ref.c" "tests/run/FuseModAB.lean"
  for m in ["A", "B"] do
    hplTo w s!"tests/run/FuseMod{m}.lean" s!"{m}.one.c" #["--runtime", "lean"]
    hplTo w s!"tests/run/FuseMod{m}.lean" s!"{m}.sp.c" #["--runtime", "lean", "--split", "2"]
    let rs ← records (w / s!"{m}.one.hpli")
    let some header := rs[0]? | fail s!"FuseMod{m}: missing interface header"
    let mod ← IO.ofExcept (header.getObjValAs? String "module")
    unless mod == s!"tests.run.FuseMod{m}" do fail s!"FuseMod{m}: unexpected interface module {mod}"
    let owner := "___hpl_in_" ++ mod.toName.mangle ""
    let ls := lns (← IO.FS.readFile (w / s!"{m}.one.c"))
    let workers ← [s!"fold{m}", s!"sum{m}"].mapM fun f =>
      match fusedWorker ls f owner with
      | some sym => pure sym
      | none => fail s!"{mod}: {f} has no call to a module-local fused Array.range worker"
    unless workers.eraseDups.length == 2 do fail s!"{mod}: fold and sum share a fused worker"
  let cs ← allC w
  compile w #["-fPIC"] cs
  leanc "link ref" (#[(w / "main.ref.o").toString, (w / "A.ref.o").toString, (w / "B.ref.o").toString, "-o", (w / "ref").toString])
  let refOut ← binOut w "ref"
  IO.FS.createDirAll (w / "nm")
  for v in ["one", "sp"] do
    let mut sets : Array (List String) := #[]
    for m in ["A", "B"] do
      let srcs := (← listOf w s!"{m}.{v}" ".c")
      compile w #["-fPIC"] srcs (outDir := some (w / "nm")) (plain := true)
      sets := sets.push (← symsOf ((srcs.map fun n => (w / "nm" / (base n ++ ".o")).toString)))
    let both := sets[0]!.filter (sets[1]!.contains ·)
    unless both.isEmpty do fail s!"{v}: both modules define these global symbols: {both.take 10}"
    let objs := (← objsOf w s!"A.{v}") ++ (← objsOf w s!"B.{v}")
    leanc s!"link {v}" (#[(w / "main.ref.o").toString] ++ objs ++ #["-o", (w / v).toString])
    unless (← binOut w v) == refOut do fail s!"{v}: the program's output differs from Lean's"
    leanc s!"shared {v}" (#["-shared"] ++ objs ++ #["-o", (w / s!"lib{v}.so").toString])
  return "two modules fusing Array.range and List.range into their own consumers define no global symbol in common (--all, and --split 2); linked statically and shared, output equal to Lean's"

@[expect script "{dir}", msg "^ok: FuseMods: "]
def main (args : List String) : IO UInt32 := finish "FuseMods" (check args.head!)
