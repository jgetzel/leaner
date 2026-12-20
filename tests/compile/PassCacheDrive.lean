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
  let wp := w.toString
  let env := #[("LEAN_PATH", some wp)]
  let pcrun (nm : String) (extra : Array String) : IO String := do
    let use := (w / "tests" / "compile" / "PassCacheUse.lean").toString
    let (c, _, e) ← R.parts <$> exec hplExe (#[use, "-o", (w / s!"{nm}.c").toString, "--pass-cache", (w / "cache").toString, "-Z", "timings"] ++ extra) env
    unless c == 0 do fail s!"{nm}: hpl failed\n{tailOf e}"
    IO.FS.writeFile (w / s!"{nm}.err") e
    discard <| R.parts <$> exec hplExe #[use, "-o", (w / s!"{nm}.ref.c").toString] env
    unless (← IO.FS.readFile (w / s!"{nm}.c")) == (← IO.FS.readFile (w / s!"{nm}.ref.c")) do fail s!"{nm}: the C differs from an uncached run's"
    return "\n".intercalate ((e.splitOn "\n").filterMap fun l => match tabs l with | "time" :: "passcache" :: v :: _ => some v | _ => none)
  let pclib : IO Unit := discard <| runOk "lean PassCacheLib" "lean" #["-o", (w / "tests" / "compile" / "PassCacheLib.olean").toString, (w / "tests" / "compile" / "PassCacheLib.lean").toString]
  IO.FS.createDirAll (w / "tests" / "compile")
  for n in ["PassCacheLib", "PassCacheUse"] do IO.FS.writeFile (w / "tests" / "compile" / s!"{n}.lean") (← IO.FS.readFile s!"tests/compile/{n}.lean")
  pclib
  unless (← pcrun "first" #[]) == "miss" do fail "the first build is not a miss"
  unless (← pcrun "again" #[]) == "hit" do fail "the same build again is not a hit"
  unless (← pcrun "checked" #["-T", "pass-cache-check"]) == "hit" do fail "-T pass-cache-check"
  let lib := w / "tests" / "compile" / "PassCacheLib.lean"
  IO.FS.writeFile lib (mapLines (← IO.FS.readFile lib) fun l => if l.endsWith "n + 1" then (l.dropEnd 1).toString ++ "2" else l)
  pclib
  unless (← pcrun "unused" #[]) == "hit" do fail "an edit of a function the importer does not read is not a hit"
  IO.FS.writeFile lib (mapLines (← IO.FS.readFile lib) fun l => if l.startsWith "def step" then "@[export pc_step_515] " ++ l else l)
  pclib
  unless (← pcrun "export" #[]) == "miss" do fail "a new symbol of the called function is not a miss"
  unless has (← IO.FS.readFile (w / "export.c")) "pc_step_515" do fail "the importer's C does not call the exported symbol"
  let use := w / "tests" / "compile" / "PassCacheUse.lean"
  IO.FS.writeFile use (replaceFirstPerLine (← IO.FS.readFile use) "walk 100000" "walk 100001")
  unless (← pcrun "own" #["-T", "pass-cache-check"]) == "miss" do fail "an edit of the module itself is not a miss"
  let own := (← IO.FS.readFile (w / "own.err")).splitOn "\n"
  let counts (name : String) := own.filterMap fun l =>
    match tabs l with
    | _ :: stage :: h :: m :: _ => if stage != name then none else (((h.dropPrefix? "hit=").map (·.toString)).bind String.toNat?).bind fun hh => (((m.dropPrefix? "miss=").map (·.toString)).bind String.toNat?).map fun mm => (hh, mm)
    | _ => none
  let some (fh, fm) := (counts "fncache").head? | fail "the module's own edit: no fncache line"
  unless fh > 0 && fm > 0 && fm < fh do fail s!"the module's own edit: per-function cache hit/miss '{fh} {fm}', expected more hits than misses and at least one miss"
  for (k, f) in [("compile", "Tuple"), ("shared", "Closure"), ("compile", "ListFuse"), ("compile", "Narrow"), ("compile", "Fixed")] do
    let sd ← workDir (w / s!"corpus-{f}")
    let src ← stageSrc sd s!"tests/{k}/{f}.lean"
    let b := sd / f
    for k in [1, 2] do
      let (c, so, e) ← R.parts <$> exec hplExe #[src, "-o", s!"{b}.{k}.c", "--pass-cache", (w / "corpus").toString, "-T", "pass-cache-check", "-Z", "timings", "--debug"]
      unless c == 0 do fail s!"{f}: {tailOf (so ++ e)}"
      IO.FS.writeFile (sd / s!"{k}.err") e
    discard <| runOk "ref" hplExe #[src, "-o", s!"{b}.ref.c", "--debug"]
    let e2 ← IO.FS.readFile (sd / "2.err")
    let ref ← IO.FS.readFile s!"{b}.ref.c"
    unless has e2 "passcache\thit" && (e2.splitOn "\n").any (fun l => match tabs l with
        | ["time", "fncache", h, "miss=0"] => ((h.dropPrefix? "hit=").map (·.toString)).bind String.toNat? |>.any (· > 0)
        | _ => false) && (← IO.FS.readFile s!"{b}.1.c") == ref && (← IO.FS.readFile s!"{b}.2.c") == ref do
      fail s!"{f}: no hit (module or every function), or the C differs"
  for (src, args) in [("tests/compile/ExpectAttr.lean", #[]), ("tests/compile/fused/Accept.lean", #["--decl", "callStep", "--decl", "scaled", "--decl", "u64s"])] do
    let sd ← workDir (w / s!"checked-{(src.splitOn "/").getLast!}")
    let f := (sd / (src.splitOn "/").getLast!).toString
    IO.FS.writeFile f (← IO.FS.readFile src)
    let b := sd / "x"
    let go (k : String) : IO (UInt32 × String) := do
      let (c, _, e) ← R.parts <$> exec hplExe (#[f, "-o", s!"{b}.{k}.c"] ++ args ++ #["--pass-cache", (w / "cache-checked").toString, "-T", "pass-cache-check", "-Z", "timings"])
      return (c, e)
    discard <| runOk "ref" hplExe (#[f, "-o", s!"{b}.ref.c"] ++ args)
    let ref ← IO.FS.readFile s!"{b}.ref.c"
    let checkC (k : String) : IO Unit := do
      unless (← IO.FS.readFile s!"{b}.{k}.c") == ref do fail s!"{src}: build {k} differs from the uncached C"
    let (c1, e1) ← go "1"
    let (c2, e2) ← go "2"
    unless c1 == 0 && c2 == 0 && has e1 "passcache\tmiss" && has e2 "passcache\thit" do fail s!"{src}: budgets or fused roots are not cached (exit {c1} {c2})\n{tailOf e2}"
    checkC "1"
    checkC "2"
    if src.endsWith "ExpectAttr.lean" then
      let good ← IO.FS.readFile f
      let bad := replaceFirstPerLine good "expect alloc 1" "expect alloc 0"
      changed "cons" good bad
      IO.FS.writeFile f bad
      let (c3, e3) ← go "3"
      unless c3 != 0 do fail "an edited module that violates a budget compiles"
      if ← (sd / "x.3.c").pathExists then fail "the rejected module wrote C"
      unless has e3 "passcache\tmiss" do fail s!"the edited module is not a miss: {(e3.splitOn "\n").filter (·.startsWith "time\tpass") |>.take 4} {c3} {e3.length}"
      unless has e3 "error[expect.alloc] cons: 1 > 0" do fail s!"the violated budget is not reported: {(e3.splitOn "\n").filter (!·.startsWith "time") |>.take 3}"
      IO.FS.writeFile f good
      let (c4, e4) ← go "4"
      unless c4 == 0 && has e4 "passcache\thit" do fail "the module restored after a violation is not a hit"
      checkC "4"
  if ← emitOnly then return "emit only"
  let (pc, po, pe) ← R.parts <$> exec "lake" #["env", "lean", "tests/compile/PassCacheKeyIr.lean"]
  unless pc == 0 do fail s!"tests/compile/PassCacheKeyIr.lean (global state the cached computation reads, outside its key)\n{tailOf (po ++ pe)}"
  let decls := ((po ++ pe).splitOn "decls=").getLast!.toList.takeWhile Char.isDigit
  return s!"importer rebuilt after an unused edit of its import: hit; after a new export name of its callee or its own edit: miss, with {fh} {fm} per-function hits/misses after its own; 5 corpus files hit under -T pass-cache-check; every C equal to an uncached run's; the key covers the global state the computation reads (decls={String.ofList decls} reached)"

@[expect script "{dir}", msg "^ok: PassCache: "]
def main (args : List String) : IO UInt32 := finish "PassCache" (check args.head!)
