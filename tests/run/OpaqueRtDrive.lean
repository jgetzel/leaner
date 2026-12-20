import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

structure Mark where
  kind : String
  counts : List (String × Nat)

def Mark.get (m : Mark) (k : String) : Nat := (m.counts.lookup k).getD 0

def parseMark (l : String) : Option Mark :=
  match l.splitOn " " with
  | "oprt" :: kind :: fs =>
    some ⟨kind, fs.filterMap fun f => match f.splitOn "=" with
      | [k, v] => v.toNat?.map (k, ·)
      | _ => none⟩
  | _ => none

def marks (err : String) : List Mark := (lns err).filterMap parseMark

def markAt (ms : List Mark) (shape scn : Nat) : Option Mark :=
  ms.find? fun m => m.get "shape" == shape && m.get "scn" == scn

def layoutKinds : List String := ["ctor", "closure", "array", "sarray", "string", "thunk", "task", "ref", "objects"]

def showMark (m : Mark) : String := " ".intercalate (layoutKinds.map fun k => s!"{k}={m.get k}")

def shapes : List String := ["cell", "u64s", "smalls", "nodes", "tris", "shape", "shapes", "outer", "outers", "floats", "big", "tree", "tok", "hold"]

def hplLayout : List (String × (Nat × Nat × Nat × Nat)) :=
  [("cell", (2, 1, 0, 3)), ("u64s", (1, 0, 1, 0)), ("smalls", (1, 0, 1, 0)), ("nodes", (1, 7, 0, 12)), ("tris", (1, 7, 0, 18)),
   ("shape", (2, 1, 0, 2)), ("shapes", (5, 3, 0, 4)), ("outer", (3, 2, 0, 4)), ("outers", (11, 11, 0, 20)), ("floats", (1, 0, 1, 0)),
   ("big", (2, 1, 0, 3)), ("tree", (8, 0, 0, 7)), ("tok", (5, 0, 0, 2)), ("hold", (6, 1, 0, 7))]

def leanLayout : List (String × (Nat × Nat × Nat × Nat)) :=
  [("cell", (1, 1, 0, 3)), ("u64s", (10, 1, 0, 0)), ("smalls", (10, 1, 0, 0)), ("nodes", (6, 7, 0, 12)), ("tris", (6, 7, 0, 18)),
   ("shape", (1, 1, 0, 2)), ("shapes", (4, 3, 0, 4)), ("outer", (2, 2, 0, 4)), ("outers", (10, 11, 0, 20)), ("floats", (10, 1, 0, 0)),
   ("big", (1, 1, 0, 3)), ("tree", (7, 0, 0, 7)), ("tok", (4, 0, 0, 2)), ("hold", (5, 1, 0, 7))]

def layoutOf (m : Mark) : Nat × Nat × Nat × Nat := (m.get "ctor", m.get "array", m.get "sarray", m.get "string")

def checkLayouts (who : String) (ms : List Mark) (want : List (String × (Nat × Nat × Nat × Nat))) : IO Unit := do
  for (name, w) in want do
    let some i := shapes.findIdx? (· == name) | fail s!"OpaqueRt: no shape {name}"
    let some m := markAt ms i 0 | fail s!"OpaqueRt: {who} printed no mark for shape {name}"
    unless layoutOf m == w && m.get "closure" == 1 do
      fail s!"OpaqueRt: {who}: the closure over {name} reaches (ctor, array, sarray, string) = {layoutOf m}, expected {w}\n{showMark m}"

def checkScenarios (who : String) (ms : List Mark) : IO Unit := do
  unless ms.length == 126 do fail s!"OpaqueRt: {who} printed {ms.length} marks, expected 126 (14 shapes, 9 scenarios)"
  for i in List.range shapes.length do
    let some plain := markAt ms i 0 | fail s!"OpaqueRt: {who}: no plain mark_mt for shape {shapes[i]!}"
    let some shared := markAt ms i 6 | fail s!"OpaqueRt: {who}: no shared mark_mt for shape {shapes[i]!}"
    let some persist := markAt ms i 1 | fail s!"OpaqueRt: {who}: no mark_persistent for shape {shapes[i]!}"
    let some sharedP := markAt ms i 7 | fail s!"OpaqueRt: {who}: no shared mark_persistent for shape {shapes[i]!}"
    unless showMark plain == showMark shared && showMark persist == showMark sharedP && showMark plain == showMark persist do
      fail s!"OpaqueRt: {who}: a closure shared with a second closure reaches other objects than the unshared one for shape {shapes[i]!}\n{showMark plain}\n{showMark shared}"
    let some thunk := markAt ms i 2 | fail s!"OpaqueRt: {who}: no thunk mark for shape {shapes[i]!}"
    let some forced := markAt ms i 3 | fail s!"OpaqueRt: {who}: no forced thunk mark for shape {shapes[i]!}"
    let some ref := markAt ms i 4 | fail s!"OpaqueRt: {who}: no ref mark for shape {shapes[i]!}"
    let some refP := markAt ms i 5 | fail s!"OpaqueRt: {who}: no persistent ref mark for shape {shapes[i]!}"
    let some task := markAt ms i 8 | fail s!"OpaqueRt: {who}: no task mark for shape {shapes[i]!}"
    unless thunk.get "thunk" == 1 && forced.get "thunk" == 1 && ref.get "ref" == 1 && refP.get "ref" == 1 && task.get "task" == 1 do
      fail s!"OpaqueRt: {who}: the walk did not reach the thunk, ref or task of shape {shapes[i]!}"
  for m in ms do
    let persistentOnly := m.kind == "mark_persistent"
    unless (if persistentOnly then m.get "persistent" == m.get "objects" && m.get "mt" == 0 else m.get "mt" + m.get "persistent" == m.get "objects") do
      fail s!"OpaqueRt: {who}: {m.kind} left an object of {m.get "objects"} unmarked: {showMark m}"

def fnBody (c f : String) : List String :=
  (((lns c).dropWhile (· != s!"/* hpl: {f} */")).drop 1).takeWhile (!·.startsWith "/* hpl: ")

def assigned (body : List String) (v : String) : Option String := do
  let l ← body.find? (·.startsWith s!"{v} = ")
  afterKey l s!"{v} = "

def capturedRhs (body : List String) : Option String := do
  let alloc ← body.find? (has · " = lean_alloc_closure((void*)hpl_ft_")
  let name := (alloc.splitOn " = ").head!
  let set := s!"lean_closure_set({name}, 1, "
  let l ← body.find? (·.startsWith set)
  let arg ← afterKey l set
  assigned body (arg.splitOn ")").head!

def builder (c rhs : String) : Option (List String × String) := do
  let sym := (rhs.splitOn "(").head!
  guard (sym.startsWith "hpl_l_" || sym.startsWith "l_")
  let header (l : String) := l.endsWith ") {" && has l s!"lean_object* {sym}("
  let lines := ((lns c).dropWhile (fun l => !header l)).drop 1
  let body := lines.takeWhile fun l => !(l.startsWith "/* hpl: " || l.startsWith "static " || l.startsWith "LEAN_EXPORT ")
  let [ret] := body.filter (·.startsWith "return ") | none
  let result ← afterKey ret "return "
  let value := (result.dropEnd 1).toString
  return (body, (assigned body value).getD result)

def arraySeed (body : List String) (rhs : String) : Option String := do
  let call ← afterKey rhs "("
  let args := (call.splitOn ")").head!.splitOn ", "
  args.findSome? fun arg => (assigned body arg).filter fun e => e.startsWith "hpl_a" && has e "_mk_empty("

def capture (body : List String) (fn : String) : IO String := do
  let some rhs := capturedRhs body | fail s!"OpaqueRt: {fn} has no captured value in a flat closure"
  return rhs

def commentOf : List String → String → String → Option String
  | [], _, _ => none
  | l :: rest, pfx, id => if l.startsWith "/* " && (rest.take 3).any (has · s!"{pfx}{id}_") then some l else commentOf rest pfx id

def idAfter (l pfx suffix : String) : String :=
  (((l.splitOn suffix).head!).splitOn pfx).getLast!

def checkCapture (c : String) (fn : String) (arr : Bool) (comment : String) : IO Unit := do
  let body := fnBody c fn
  let rhs ← capture body fn
  if arr then
    unless !has rhs "_box" do fail s!"OpaqueRt: {fn} converts its array to Lean's layout before capturing it: {rhs}"
    let seed := arraySeed body rhs <|> (builder c rhs).bind fun (b, r) =>
      if has r "_box" then none else arraySeed b r
    let some mk := seed | fail s!"OpaqueRt: {fn} does not capture the result of a native array builder: {rhs}"
    let id := idAfter mk "hpl_a" "_mk_empty("
    let some k := commentOf (lns c) "hpl_a" id | fail s!"OpaqueRt: {fn}: no layout comment for the array type hpl_a{id}"
    unless k == comment do fail s!"OpaqueRt: {fn} captures an array of layout {k}, expected {comment}"
  else
    unless rhs.startsWith "hpl_s" && has rhs "_boxm_s(" do fail s!"OpaqueRt: {fn} does not box its record into a slot cell before capturing it: {rhs}"
    let id := idAfter rhs "hpl_s" "_boxm_s("
    let some k := commentOf (lns c) "hpl_s" id | fail s!"OpaqueRt: {fn}: no layout comment for the record type hpl_s{id}"
    unless k == comment do fail s!"OpaqueRt: {fn} captures a record {k}, expected {comment}"

def checkDirect (c : String) (fn pfx : String) : IO Unit := do
  let body := fnBody c fn
  let rhs ← capture body fn
  let direct (r : String) := r.startsWith pfx && !has r "_box"
  unless !has rhs "_box" && (direct rhs || (builder c rhs).any (fun (_, r) => direct r)) do
    fail s!"OpaqueRt: {fn} does not capture the heap value as built ({pfx}...): {rhs}"

def valgrindAvailable : IO Bool := do
  try
    let r ← IO.Process.output { cmd := "valgrind", args := #["--version"] }
    return r.exitCode == 0
  catch _ => return false

def check (top : FilePath) : IO String := do
  let w ← workDir top
  let src := "tests/run/OpaqueRt.lean"
  leanc "cc opaque_rt" #["-O1", "-c", "tests/run/opaque_rt.c", "-o", (w / "rt.o").toString]
  lean w false "ref.c" src
  hplTo w src "hpl.c" #["--runtime", "lean"]
  compile w #[] #["ref.c", "hpl.c"]
  linkObjs "link ref" w ["ref.o", "rt.o"] "ref"
  linkObjs "link hpl" w ["hpl.o", "rt.o"] "hpl"
  let refRun ← exec (w / "ref").toString #[]
  unless refRun.code == 0 do fail s!"OpaqueRt: Lean's own backend fails\n{tailOf (refRun.out ++ refRun.err)}"
  let outLines := (lns refRun.out).filter (!·.isEmpty)
  unless outLines.length == 14 && outLines.all (fun l => (l.splitOn ",").length == 15) do
    fail s!"OpaqueRt: Lean's output is not 14 lines of 15 results\n{refRun.out}"
  let refMarks := marks refRun.err
  checkScenarios "Lean's backend" refMarks
  checkLayouts "Lean's backend" refMarks leanLayout
  let c ← IO.FS.readFile (w / "hpl.c")
  checkCapture c "pU64s" true "/* Array (UInt64), contiguous */"
  checkCapture c "pSmalls" true "/* Array (Small), contiguous */"
  checkCapture c "pFloats" true "/* Array (Float), contiguous */"
  checkCapture c "pNodes" true "/* Array (Node), strided: 2 words per element */"
  checkCapture c "pTris" true "/* Array (Tri), strided: 3 words per element */"
  checkCapture c "pCell" false "/* Cell */"
  checkCapture c "pOuter" false "/* Outer */"
  checkCapture c "pHold" false "/* Hold */"
  checkDirect c "pBig" "lean_alloc_ctor(0, 2, 72)"
  checkDirect c "pTok" "hpl_alloc_ctor(1, 2, 0)"
  checkDirect c "pTree" "l_mkTree"
  for run in [1, 2, 3] do
    let r ← exec (w / "hpl").toString #[]
    unless r.code == 0 do fail s!"OpaqueRt: the program of hpl fails (run {run}): the runtime marked, shared or freed an hpl object wrongly\n{tailOf (r.out ++ r.err)}"
    unless r.out == refRun.out do
      fail s!"OpaqueRt: hpl's output differs from Lean's (run {run})\n--- hpl\n{r.out}\n--- lean\n{refRun.out}"
    let ms := marks r.err
    checkScenarios "hpl" ms
    checkLayouts "hpl" ms hplLayout
  let vg ← valgrindAvailable
  let mut tail := "no valgrind on PATH: the free paths were not run under it"
  if vg then
    leanc "cc memshim" #["--lto=0", "-O1", "-c", "tests/run/memshim.c", "-o", (w / "shim.o").toString]
    leanc "cc hpl.vg" #["--lto=0", "-O1", "-c", (w / "hpl.c").toString, "-o", (w / "hpl.vg.o").toString]
    leanc "link hpl.vg" #["--lto=0", (w / "hpl.vg.o").toString, (w / "rt.o").toString, (w / "shim.o").toString, "-Wl,--allow-multiple-definition", "-o", (w / "hpl.vg").toString]
    let v ← exec "valgrind" #["-q", "--error-exitcode=9", "--suppressions=tests/run/memcheck.supp", "--leak-check=full", "--errors-for-leak-kinds=definite", "--show-leak-kinds=definite", (w / "hpl.vg").toString] (limit := some 1800)
    unless v.code == 0 && v.out == refRun.out do
      fail s!"OpaqueRt: under valgrind (exit {v.code}): an hpl object is freed twice, used after free, or leaked\n{tailOf v.err 40}"
    tail := "valgrind reports no invalid access and no definite leak"
  return s!"closures over hpl values (contiguous and strided arrays, large records as cells, recursive inductives and sums from hpl_alloc_ctor, and by-value records boxed into cells) pass through Task, Thunk, IO.Ref, lean_mark_mt and lean_mark_persistent with Lean's output; {tail}"

@[expect script "{dir}", msg "^ok: OpaqueRt: "]
def main (args : List String) : IO UInt32 := finish "OpaqueRt" (check args.head!)
