import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def checkMaps (bin : FilePath) : IO Unit := do
  let perf := (← exec "perf" #["stat", "-x,", "-e", "instructions:u", "true"]).code == 0
  let measure (a b : Char) (n : Nat) : IO Nat := do
    let args := #["map", String.ofList (List.replicate n a)]
    let r ← if perf then exec "perf" (#["stat", "-x,", "-e", "instructions:u", bin.toString] ++ args)
      else exec bin.toString args
    must (r.code == 0 && r.out == String.ofList (List.replicate n b) ++ "\n") s!"String.map {a} × {n} failed\n{r.err}"
    unless perf do return 0
    let some l := (lns r.err).find? (has · "instructions") | fail s!"missing instructions count\n{r.err}"
    let some k := (l.splitOn ",").head!.toNat? | fail s!"bad instructions count {l}"
    return k
  for (a, b) in [('a', 'b'), ('é', 'ê'), ('日', '旦'), ('😀', '😁')] do
    let small ← measure a b 4096
    let large ← measure a b 16384
    must (large ≤ 8 * small) s!"String.map {a} grew from {small} to {large} instructions for 4× the input"

@[expect script "{dir}", msg "^ok: FreeStr: "]
def main (args : List String) : IO UInt32 := finish "FreeStr" do
  let d ← fresh args.head!
  let f := "tests/run/FreeStr.lean"
  let (_, lean) ← build d "lean" f #["--runtime", "lean"]
  let hh ← hpl d "hpl" f #["--runtime", "leaner", "--platform", "fixed", "--explain"]
  must (hh.code == 0) s!"--runtime leaner --platform fixed did not accept tests/run/FreeStr.lean without -Z allow-rt\n{hh.text}"
  must (hasLine hh.text (·.startsWith "rt n=0 ") && hasLn hh.text "closed n=0 call=0 closure=0 conv=0 init=0") s!"tests/run/FreeStr.lean is not at rt n=0 and closed n=0 under --runtime leaner\n{hh.text}"
  let dev ← hpl d "dev" f #["--runtime", "leaner", "--platform", "fixed", "--explain"]
  must (dev.code == 0 && hasLine dev.text (·.startsWith "rt n=0 ") && hasLn dev.text "closed n=0 call=0 closure=0 conv=0 init=0") s!"a dev build of tests/run/FreeStr.lean is not at rt n=0 and closed n=0 under --runtime leaner\n{dev.text}"
  let hb := d / "hplbin"
  linkOk #[← cc hh.c] hb
  checkMaps hb
  let bad := ["a\\xffz", "\\xc3", "\\xe2\\x82", "\\xf4\\x90\\x80\\x80", "\\x80\\x80x", "\\xed\\xa0\\x80", "\\x80\\x80\\x80", "\\xc0\\xaf", "\\xf8\\x88\\x80\\x80"]
  let badArgs := " ".intercalate (bad.map fun s => s!"\"$(printf '{s}')\"")
  let modes : List (String × List String × String) := [("plain", [], ""), ("args", ["a é", "日本", "😀"], ""), ("bad", [], badArgs), ("fail", ["fail", "x"], "")]
  let mut failed := none
  for (m, a, sh) in modes do
    let l ← runRaw d s!"lean.{m}" lean a #[] "/dev/null" sh
    let h ← runRaw d s!"hpl.{m}" hb a #[] "/dev/null" sh
    sameRaw l h s!"mode {m}"
    if m == "fail" then failed := some h
  let h := failed.get!
  must (h.code == 1 && hasLn h.etext "uncaught exception: free-str failure") s!"the uncaught error is not Lean's line with exit code 1\n{h.etext}"
  return "tests/run/FreeStr.lean (string reads and writes, String.mk, USize.repr, equality and order, array push, non-UTF-8 arguments, an uncaught error) is accepted by --runtime leaner --platform fixed at rt n=0 closed n=0 and prints Lean's bytes"
