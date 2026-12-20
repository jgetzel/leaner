import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def scBin : String := ".lake/source-check/bin/source-check"

def fx : FilePath := "tests/source-check/plant"

def sc (args : Array String) (env : Array (String × Option String) := #[]) : IO R := exec scBin args env

def fails (r : R) : List String := (lns r.out).filter (has · ": FAIL: ")

def failsOf (r : R) (sub : String) : List String := (lns r.out).filter (·.startsWith s!"{sub}: FAIL: ")

def swap (t a b : String) (what : String) : IO String := do
  must ((t.splitOn a).length == 2) s!"{what}: want one copy of {a.quote}"
  return t.replace a b

def plant (d : FilePath) (tag mod src : String) : IO (Array (String × Option String)) := do
  let dir ← absDir (d / tag)
  IO.FS.createDirAll dir
  let f := dir / s!"{mod}.lean"
  IO.FS.writeFile f src
  discard <| ok (← exec "lean" #[s!"--root={dir}", "-o", (dir / s!"{mod}.olean").toString, f.toString]) s!"lean {tag}/{mod}"
  return #[("LEAN_PATH", some dir.toString)]

def plantTree (d : FilePath) (files : List (String × String)) : IO String := do
  for (f, s) in files do
    let p := d / f
    IO.FS.createDirAll (p.parent.getD d)
    IO.FS.writeFile p s
  return d.toString

def layers (d : FilePath) (tag : String) (files : List (String × String)) (tables : List (String × String)) (extra : Array String) : IO (List String) := do
  let t ← plantTree (d / tag / "tree") files
  let given := tables.map (·.1)
  let blank := ["layers.order", "layers.known", "layers.only", "layers.roots"].filter (!given.contains ·)
  let tb ← plantTree (d / tag / "tables") (tables ++ blank.map (·, ""))
  let r ← sc (#["layers", "--tree", t, "--tables", tb] ++ extra) #[]
  return failsOf r "layers"

def changed (r : R) : List String :=
  ((failsOf r "lock").filterMap fun l => if l.startsWith "lock: FAIL: + " then (tabs l)[2]? else none).mergeSort (· ≤ ·)

def cModel (d : FilePath) (tag file : String) (decls : List String) (flags : Array String := #[]) (whole : Bool := false) : IO Unit := do
  let roots := (decls.flatMap fun x => ["--decl", x]).toArray
  let h ← hplOk d tag file (flags ++ roots ++ #["-T", "c-model"])
  let reports := (lns h.text).filter (·.startsWith "c-model\t")
  let [summary] := reports.filter (·.startsWith "c-model\tfns=")
    | fail s!"{file} needs one C model summary\n{h.text}"
  let fields := tabs summary
  let count := (dropS 4 (fields.getD 1 "")).toNat?.getD 0
  must (count ≥ decls.length) s!"{file} needs at least {decls.length} functions\n{summary}"
  let bad := (reports.find? (·.startsWith "c-model\tunparsed:")).getD ""
  must (fields.contains "unparsed=0") s!"{file} failed C readback\n{summary}\n{bad}"
  if whole then
    must (fields.contains "program=true") s!"{file} is not modelled whole\n{"\n".intercalate reports}"
    let markers := hplMarkers (← IO.FS.readFile h.c)
    for name in decls do
      must (markers.contains s!"/* hpl: {name} */") s!"{file} did not emit {name}"

@[expect script "{dir}", msg "^ok: SourceCheck: "]
def main (args : List String) : IO UInt32 := finish "SourceCheck" do
  let d ← absDir (← fresh args.head!)
  discard <| okTail (← exec "lake" #["-q", "-d", "tools/source-check", "build"]) "lake build source-check"
  discard <| okTail (← exec "lake" #["-q", "build", "leaner", "Hpl", "HplRt", "LeanerPar", "LeanerSimd", "Harness", "HplSpecs", "GearSpecs", "+Main", "+Harness", "+Fuzz"]) "lake build"
  let lp := #[("LEAN_PATH", some (← lakeEnvPath))]
  let r ← sc #["escapes", "+", "partials", "+", "reentry", "+", "views", "+", "produced", "+", "lock", "--check", "tests/source-check/statements.lock", "+", "libs", "+", "layers", "+", "envlint", "--known", "tests/source-check/envlint-known.txt"] lp
  must (r.code == 0 && (fails r).isEmpty) s!"source-check exited {r.code}\n{"\n".intercalate ((fails r).take 40)}\n{tailOf r.err}"
  let oks := (lns r.out).filter (has · ": ok: ")
  must (oks.length == 9) s!"source-check: {oks.length} ok lines, want 9\n{r.out}"
  let ep ← plant d "esc" "EscapePlant" (← IO.FS.readFile (fx / "EscapePlant.lean"))
  let r ← sc #["escapes", "--root", "EscapePlant", "--scan", "EscapePlant", "--allow", (fx / "escapes.allow").toString] ep
  let e := failsOf r "escapes"
  must (r.code == 1 && e.length == 11) s!"escapes on the plant: exit {r.code}, {e.length} failures, want 11\n{r.out}"
  for w in ["new escape [unsafe] in plantedUnsafe:", "new escape [implemented_by] in plantedBody (DANGEROUS", "plantedGone [unsafe] has no escape left", "plantedDanger is dangerous and names no board task",
    "new escape [unsafe] in plantedTerm:", "new escape [ptrEq] in plantedTerm:", "new escape [implemented_by] in plantedTerm:", "new escape [implemented_by] in plantedPlain:", "new escape [unsafeCast] in PlantedCfCast:"] do
    must (e.any (has · w)) s!"escapes on the plant: no failure with {w}\n{r.out}"
  must (!e.any (has · "PlantedTag")) s!"escapes on the plant: Lean's own ctorIdx of PlantedTag is reported\n{r.out}"
  must (!e.any (has · "in PlantedCf:")) s!"escapes on the plant: Lean's own overrides of the computed field of PlantedCf are reported\n{r.out}"
  discard <| plant d "libs" "LibPlant" "import Std.Data.HashMap\n"
  let lf := (d / "libs" / "LibPlant.lean").toString
  let r ← sc #["libs", "--file", lf, "--pkg", "LibPlant", "--pkg", "Init"] lp
  let e := failsOf r "libs"
  must (r.code == 1 && e.length == 1 && e.any (has · "LibPlant.lean: imports Std.Data.HashMap, outside")) s!"libs on the plant: exit {r.code}, want 1 failure naming Std.Data.HashMap\n{r.out}"
  let r ← sc #["libs", "--file", lf, "--pkg", "LibPlant", "--pkg", "Init", "--pkg", "Std"] lp
  must (r.code == 0 && (failsOf r "libs").isEmpty) s!"libs on the plant with Std allowed: exit {r.code}\n{r.out}"
  let pp ← plant d "part" "PartialPlant" (← IO.FS.readFile (fx / "PartialPlant.lean"))
  let r ← sc #["partials", "--root", "PartialPlant", "--scan", "PartialPlant", "--list", (fx / "partial-allowed.txt").toString] pp
  let e := failsOf r "partials"
  must (r.code == 1 && e.length == 2) s!"partials on the plant: exit {r.code}, {e.length} failures, want 2\n{r.out}"
  must (e.any (has · "partial def plantedPartial is not on")) s!"partials: the unlisted plantedPartial passes\n{r.out}"
  must (e.any (has · ":2: resolve is no partial def any more")) s!"partials: the stale line of resolve passes\n{r.out}"
  let rp ← plant d "reentry" "ReentryPlant" (← IO.FS.readFile (fx / "ReentryPlant.lean"))
  let r ← sc #["reentry", "--root", "ReentryPlant", "--scan", "ReentryPlant"] rp
  let e := failsOf r "reentry"
  must (r.code == 1 && e.length == 1 && e.any (has · "ReentryPlant.lean:1: plantedStaged computes 1 let value(s)")) s!"reentry on the plant: exit {r.code}, want one failure naming plantedStaged\n{r.out}"
  let vp ← plant d "views" "ViewsPlant" (← IO.FS.readFile (fx / "ViewsPlant.lean"))
  let r ← sc #["views", "--root", "ViewsPlant", "--scan", "ViewsPlant"] vp
  let e := failsOf r "views"
  must (r.code == 1 && e.length == 2 && e.any (has · "Hpl.plantedKeyed takes a variable") && e.any (has · "Hpl.plantedLoop builds Hpl.Decl.wants inside a function")) s!"views on the plant: exit {r.code}, want failures naming plantedKeyed and plantedLoop\n{r.out}"
  let pp ← plant d "produced" "ProducedPlant" (← IO.FS.readFile (fx / "ProducedPlant.lean"))
  let r ← sc #["produced", "--root", "ProducedPlant", "--scan", "ProducedPlant"] pp
  let e := failsOf r "produced"
  must (r.code == 1 && e.length == 1 && e.any (has · "Hpl.plantedRelaid builds a Place.TL with another layout")) s!"produced on the plant: exit {r.code}, want one failure naming plantedRelaid\n{r.out}"
  let lsrc ← IO.FS.readFile (fx / "LockPlant.lean")
  let l0 ← plant d "lock0" "LockPlant" lsrc
  let lock := (d / "plant.lock").toString
  let lockArgs := #["lock", "--root", "LockPlant", "--scan", "LockPlant"]
  discard <| ok (← sc (lockArgs ++ #["--write", lock]) l0) "lock --write on the plant"
  must (((lns (← IO.FS.readFile lock)).filter (· != "")).length == 4) s!"{lock}: want 4 records\n{← IO.FS.readFile lock}"
  let cases : List (String × String × String × List String) := [
    ("statement", "∀ (c : Nat), c + 0 = c", "∀ (c : Nat) (_ : True), c + 0 = c", ["capstone"]),
    ("definition", "n + 1", "n + 2", ["total"]),
    ("field", "lean : Nat", "lean : Bool", ["Admitted"]),
    ("proof", "by intros; rfl", "by intro c; exact rfl", []),
    ("spacing", "theorem kept : total 0 = total 0 := rfl", "theorem  kept :  total 0 = total 0  :=  rfl", [])]
  for (tag, a, b, want) in cases do
    let env ← plant d s!"lock-{tag}" "LockPlant" (← swap lsrc a b s!"lock plant {tag}")
    let r ← sc (lockArgs ++ #["--check", lock]) env
    let got := changed r
    must (got == want && (r.code == 0) == want.isEmpty) s!"lock: planting {tag} changes {got}, want {want} (exit {r.code})\n{r.out}"
  let order ← IO.FS.readFile "tests/source-check/layers.order"
  let roots ← IO.FS.readFile "tests/source-check/layers.roots"
  let low := "module\n\npublic import Hpl.Pass.B\n"
  let r1 ← layers d "up" [("Hpl/Base/A.lean", low), ("Hpl/Pass/B.lean", "module\n")] [("layers.order", order)] #["--checks", "order"]
  must (r1.length == 1 && r1.any (has · "upward import Hpl.Pass.B (Base -> Pass)")) s!"a planted upward import was not refused: {r1}"
  let known := "Hpl/Base/A.lean\tHpl.Pass.B\tplanted\n"
  let r2 ← layers d "known" [("Hpl/Base/A.lean", low), ("Hpl/Pass/B.lean", "module\n")] [("layers.order", order), ("layers.known", known)] #["--checks", "order"]
  must r2.isEmpty s!"a listed edge was refused: {r2}"
  let r3 ← layers d "stale" [("Hpl/Base/A.lean", low), ("Hpl/Pass/B.lean", "module\n")] [("layers.order", order), ("layers.known", known ++ "Hpl/Base/A.lean\tHpl.Pass.C\tplanted\n")] #["--checks", "order"]
  must (r3.length == 1 && r3.any (has · "stale known edge")) s!"a stale known edge was not refused: {r3}"
  let r4 ← layers d "unk" [("Hpl/Mystery/A.lean", "module\n")] [("layers.order", order)] #["--checks", "order"]
  must (r4.length == 1 && r4.any (has · "not in the layer table")) s!"a directory missing from the table was not refused: {r4}"
  let r5 ← layers d "forms" [("Hpl/Base/A.lean", "module\n\nimport all Hpl.Check.X\npublic meta import Hpl.Driver.Y\nprivate import Hpl.Pass.Z\n"), ("Hpl/Check/X.lean", "module\n")] [("layers.order", order)] #["--checks", "order"]
  must (r5.length == 3) s!"an import form was missed: {r5}"
  let rule := "Hpl.Check.X\tHpl/Check/Y.lean\tplanted\n"
  let o1 ← layers d "own" [("Hpl/Check/X.lean", "module\n"), ("Hpl/Check/Y.lean", "module\n\nimport Hpl.Check.X\n"), ("Hpl/Pass/Z.lean", "module\n\nimport Hpl.Check.X\n"), ("Top.lean", "module\n\nimport all Hpl.Check.X\n")] [("layers.only", rule)] #["--checks", "only", "--only-dir", "Hpl", "--only-dir", "tests"]
  must (o1.length == 2 && o1.all (has · "which only Hpl/Check/Y.lean may import")) s!"an importer outside the list was not refused: {o1}"
  let o2 ← layers d "own2" [("Hpl/Check/X.lean", "module\n"), ("Hpl/Pass/Z.lean", "module\n")] [("layers.only", rule)] #["--checks", "only", "--only-dir", "Hpl"]
  must (o2.length == 1 && o2.any (has · "stale only-importer edge")) s!"a stale only-importer edge was not refused: {o2}"
  let libTree := [("gear/Gear/A.lean", "module\n\nimport Gear.B\nimport Hpl.Base.C\nimport Mathlib.Order.Basic\n"), ("gear/Gear/B.lean", "module\n\nimport GearSpecs.P\n"),
    ("gear/GearSpecs/P.lean", "module\n\nimport Gear.B\nimport Std.Data.HashMap\n"), ("Hpl/Base/C.lean", "module\n\nimport Gear.A\n")]
  let l1 ← layers d "lib" libTree [("layers.order", order)] #["--checks", "order"]
  must (l1.length == 2 && l1.any (has · "upward import Hpl.Base.C (Gear -> Base)") && l1.any (has · "upward import GearSpecs.P (Gear -> GearSpecs)")) s!"a library import of hpl or of its specs was not refused: {l1}"
  let l2 ← layers d "libroots" libTree [("layers.roots", roots)] #["--checks", "roots"]
  must (l2.length == 3 && l2.all (has · "gear/Gear/")) s!"library imports outside its roots were not refused, or spec imports were: {l2}"
  let narrowed ← layers d "scope" [("Hpl/Base/A.lean", low), ("Hpl/Pass/B.lean", "module\n"), ("Hpl/Base/D.lean", low)] [("layers.order", order)] #["--checks", "order", "--only", "Hpl.Base.D"]
  must (narrowed.length == 1 && narrowed.all (has · "Hpl/Base/D.lean")) s!"layers --only checks files outside the touched module: {narrowed}"
  let ev ← plant d "envlint" "EnvPlant" (← IO.FS.readFile (fx / "EnvPlant.lean"))
  let r ← sc #["envlint", "--root", "EnvPlant", "--scan", "EnvPlant", "--known", (fx / "envlint-known.txt").toString] ev
  let e := failsOf r "envlint"
  must (r.code == 1 && e.length == 2 && e.any (has · "plantedUnused [unusedArguments]") && e.any (has · ":1: plantedGone [unusedArguments] has no finding left")) s!"envlint on the plant: exit {r.code}, want a new finding and a stale line\n{r.out}"
  let wd ← plantTree (d / "warn") [("WarnPlant.trace", "{\"log\": [{\"message\": \"WarnPlant.lean:3:4: Variable name `x` is not explicitly referenced.\\n\\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\", \"level\": \"warning\"}, {\"message\": \"cmd\", \"level\": \"trace\"}]}\n")]
  let r ← sc #["warnings", "--lib", wd, "--only", "WarnPlant"] #[]
  let e := failsOf r "warnings"
  must (r.code == 1 && e.length == 1 && e.any (has · "WarnPlant.lean:3:4: warning: Variable name") && e.any (has · "[linter.unusedVariables]")) s!"warnings on the plant: exit {r.code}\n{r.out}"
  let r ← sc #["warnings", "--lib", wd, "--only", "WarnPlant", "--count"] #[]
  must (r.code == 0 && (lns r.out).any (has · "count\twarning\tlinter.unusedVariables\t1")) s!"warnings --count on the plant: exit {r.code}\n{r.out}"
  let r ← sc #["escapes", "--only", "Hpl.Pass.Fold", "+", "partials", "--only", "Hpl.Pass.Fold", "+", "reentry", "--only", "Hpl.Pass.Fold", "+", "views", "--only", "Hpl.Pass.Fold", "+", "produced", "--only", "Hpl.Pass.Fold", "+", "libs", "--only", "Hpl.Pass.Fold", "+", "layers", "--only", "Hpl.Pass.Fold", "+", "lock", "--only", "Hpl.Specs.Pass.Unbox.Const", "--check", "tests/source-check/statements.lock", "+", "envlint", "--only", "Hpl.Pass.Fold"] lp
  must (r.code == 0 && ((lns r.out).filter (has · ": ok: ")).length == 9) s!"source-check --only on one module: exit {r.code}\n{r.out}"
  let cm ← exec "lake" #["env", "lean", "tests/source-check/CModel.lean"]
  must (cm.code == 0 && cm.out.trimAscii.isEmpty && cm.err.trimAscii.isEmpty) s!"tests/source-check/CModel.lean has diagnostics\n{tailOf cm.both}"
  let abuf := "tests/run/AbufLive.lean"
  let [defs, _] := (← IO.FS.readFile abuf).splitOn "@[expect run" | fail s!"{abuf} needs one run entry"
  let model := d / "Abuf.lean"
  IO.FS.writeFile model defs
  let roots := ["drop", "copy"]
  cModel d "model" model.toString roots #["--runtime", "lean"] (whole := true)
  cModel d "a" abuf roots
  cModel d "s" "tests/shared/Scalar.lean" ["arith", "flt", "sumLoop", "isEven", "logic", "joinVal", "mixed"]
  return s!"{"; ".intercalate (oks.map fun l => l.replace ": ok: " " ")}; planted escapes, partials, reentry, views, produced, layers, environment-linter findings, warnings, lock changes and a compiler import of a foreign package caught; --only scopes each rule to the touched modules; C model reads back"
