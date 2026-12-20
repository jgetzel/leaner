import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def specSym? (l : String) : Option String := Id.run do
  let cs := l.toList.toArray
  for p in [0:cs.size] do
    if p + 1 < cs.size && cs[p]! == 'l' && cs[p + 1]! == '_' then
      let mut e := p + 2
      while e < cs.size && wordCh cs[e]! do e := e + 1
      if e < cs.size && cs[e]! == '(' then
        let t := String.ofList (cs.extract p e).toList
        match (dropS 2 t).splitOn "___at___" with
        | _ :: rest@(_ :: _) => if has ("___at___".intercalate rest) "_spec__" then return some t
        | _ => pure ()
  return none

def useShape (l : String) : Bool :=
  match l.toList with
  | c :: _ =>
    let r := l.toList.dropWhile wordCh
    let r := match r with
      | '*' :: t => t
      | t => t
    (c.isAlpha || c == '_') && (match r with
      | ' ' :: 'l' :: '_' :: t => (match t.dropWhile wordCh with
        | '(' :: _ => l.endsWith ");"
        | _ => false)
      | _ => false)
  | [] => false

def specCalls (files : Array String) : IO String := do
  let mut defs : Array (String × String) := #[]
  let mut uses : Array (String × String) := #[]
  for f in files.qsort (· < ·) do
    for l in lns (← IO.FS.readFile f) do
      if let some s := specSym? l then
        if l.startsWith "LEAN_EXPORT " && l.endsWith "{" then defs := defs.push (s, f)
        else if !(l.startsWith "LEAN_EXPORT " || l.startsWith "static ") && useShape l && !uses.contains (f, s) then uses := uses.push (f, s)
  let out := (uses.map fun (f, s) => s!"spec.call\t{f}\t{s}\t{(((defs.filter (·.1 == s)).back?).map (·.2)).getD "-"}").qsort (· < ·)
  return String.join (out.toList.map (· ++ "\n")) ++ s!"spec.calls\t{out.size}\n"

def check (top : FilePath) : IO String := do
  let w ← workDir top
  IO.FS.createDirAll (w / "hpli" / "tests" / "run")
  lean w true "lib.ref.c" "tests/run/SpecLib.lean"
  let runtime := #["--runtime", "lean"]
  hplTo w "tests/run/SpecLib.lean" "hpli/tests/run/SpecLib.c" runtime
  lean w false "main.ref.c" "tests/run/Spec.lean"
  let sc ← specCalls #[(w / "main.ref.c").toString, (w / "lib.ref.c").toString]
  let calls := (lns sc).filter fun l => l.startsWith "spec.call\t" && l.endsWith "lib.ref.c" && seqIn l ["spec.call\t", "main.ref.c\t", "\t", "lib.ref.c"]
  unless calls.length == 3 do fail s!"Lean's C for Spec does not call 3 specialisations of SpecLib (the test shows nothing)\n{sc}"
  let hp := (w / "hpli").toString
  let (nc, nn) ← R.merged <$> exec hplExe (#["tests/run/Spec.lean", "-o", (w / "nc.c").toString, "--explain", "-Z", "disable=clone", "--hpli", hp] ++ runtime) #[("LEAN_PATH", some w.toString)]
  unless nc == 0 do fail s!"-Z disable=clone fails with the library's interface\n{tailOf nn}"
  let abiFns := ((lns nn).filter (·.startsWith "abi.")).filterMap (fun l => (l.splitOn "\t")[1]?) |>.eraseDups
  let nch ← IO.FS.readFile (w / "nc.hpli")
  for f in abiFns do
    unless has nch s!"\"fn\":\"{f}\",\"kind\":\"refined\"" do fail s!"an abi record in {f}, which has no refined clone"
  hplTo w "tests/run/Spec.lean" "def.c" (#["--hpli", hp] ++ runtime)
  let rs ← records (w / "hpli" / "tests" / "run" / "SpecLib.hpli")
  let s ← symOf rs "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SpecLib.sumP.spec_0" "worker" true
  let ncC ← IO.FS.readFile (w / "nc.c")
  let defC ← IO.FS.readFile (w / "def.c")
  unless has ncC s!"= {s}(" do fail s!"no call of the worker {s} of the fold SpecLib specialised"
  let lw ← IO.FS.readFile (w / "hpli" / "tests" / "run" / "SpecLib.hpli")
  unless (lns lw).any (fun l => has l "\"fn\":\"SpecLib.lookWith\",\"kind\":\"refined\"" && has l "{\"pi\":[\"UInt64\",\"UInt64\"]}") do fail "SpecLib.lookWith's refined record has no shape for its function parameter"
  for f in ["Std.DHashMap.Internal.Raw₀.insert._at_.SpecLib.fill.spec_0._redArg", "Std.DHashMap.Internal.Raw₀.Const.getD._at_.SpecLib.look.spec_0._redArg", "SpecLib.fill", "SpecLib.look", "SpecLib.lookWith"] do
    let s ← symOf rs f "refined" true
    for (v, c) in [("nc", ncC), ("def", defC)] do
      unless has c s!"= {s}(" do fail s!"{v}: no call of the refined clone {s}"
  compile w #[] #["lib.ref.c", "main.ref.c", "nc.c", "def.c"]
  leanc "cc" #["-O3", "-c", (w / "hpli" / "tests" / "run" / "SpecLib.c").toString, "-o", (w / "lib.hpl.o").toString]
  leanc "link ref" #[(w / "main.ref.o").toString, (w / "lib.ref.o").toString, "-o", (w / "ref").toString]
  let refOut ← binOut w "ref"
  for v in ["nc", "def"] do
    leanc s!"link {v}" #[(w / s!"{v}.o").toString, (w / "lib.hpl.o").toString, "-o", (w / v).toString]
    unless (← binOut w v) == refOut do fail s!"{v} does not link, fails or its output differs"
  return "3 specialisations of SpecLib called from Spec (Lean's cache): the fold by its worker, insert/getD and fill/look/lookWith by their refined clones (with -Z disable=clone an abi record only in unrefined originals that have a refined clone; refined clones called with the default copies too); output equal"

@[expect script "{dir}", msg "^ok: Spec: "]
def main (args : List String) : IO UInt32 := finish "Spec" (check args.head!)
