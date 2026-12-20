import Leaner.Annot.Expect
import Hpl.Base.Frontend
import Hpl.Front.AbiLayout
import Harness.Base
import Harness.Strip
import Harness.Re
import Harness.Drive
import Harness.OracleCacheGc
import Harness.Coverage

open Lean System Harness.Base Harness.Strip Harness.Re

namespace Harness.Test

def names (d s : String) : Bool :=
  s == d || s.startsWith (d ++ ".") || has s ("._at_." ++ d ++ ".") || s.endsWith ("._at_." ++ d)

def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

structure Pipe where
  exit : Nat
  lines : Array String
  stdout : String

abbrev M := ExceptT String IO

initialize extraPath : IO.Ref (List String) ← IO.mkRef []

def childEnv : IO (Array (String × Option String)) := do
  let lib ← IO.FS.realPath (".lake" / "build" / "lib" / "lean")
  let lib := ":".intercalate ((← extraPath.get) ++ [lib.toString])
  let lp := match ← IO.getEnv "LEAN_PATH" with
    | some v => if v.isEmpty then lib else s!"{lib}:{v}"
    | none => lib
  return #[("LEAN_PATH", some lp), ("STEP_TIMEOUT", some (toString (← stepLimit)))]

def stage (dir : FilePath) (f : FilePath) : IO Unit := do
  let o := dir / "src" / f
  unless ← o.pathExists do
    IO.FS.createDirAll (o.parent.getD dir)
    IO.FS.writeFile o (stripExpect (← IO.FS.readFile f))

def proc (what cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) : M IO.Process.Output := do
  let r ← IO.Process.output { cmd, args, env, cwd, stdin := .null }
  if r.exitCode != 0 then throw s!"{what}: {cmd} exited {r.exitCode}\n{tailOf (r.stdout ++ r.stderr)}"
  return r

def pipe (dir : FilePath) (tag : String) (args : Array String) (cwd : Option FilePath := none) (gib : Option Nat := none) (check : Bool := false) : M Pipe := do
  let cwd ← match cwd with
    | some c => pure (some c)
    | none =>
      let mut staged := false
      if ← (dir / "src").pathExists then
        for a in args do
          let p : FilePath := ⟨a⟩
          if a.endsWith ".lean" && p.isRelative && !a.startsWith ".lake" && (← p.pathExists) then
            stage dir p
            staged := true
      pure (if staged then some (dir / "src") else none)
  let scope : Array String ← match gib with
    | some g =>
      let ok ← (IO.Process.output { cmd := "systemd-run", args := #["--user", "--scope", "-q", "true"], stdin := .null }).toBaseIO
      pure (if ok.toOption.any (·.exitCode == 0) then #["systemd-run", "--user", "--scope", "-q", "-p", s!"MemoryMax={g}G", "-p", "MemorySwapMax=0", "--"] else #[])
    | none => pure #[]
  let e ← match ← suiteOption "with" with
    | some p => pure (FilePath.mk p)
    | none => IO.FS.realPath ".lake/build/bin/leaner"
  let hcmd := #[e.toString]
  let r ← IO.Process.output { cmd := scope.getD 0 "timeout", args := (scope.extract 1 scope.size) ++ (if scope.isEmpty then #[] else #["timeout"]) ++ #[toString (← stepLimit)] ++ hcmd ++ args, env := ← childEnv, stdin := .null, cwd }
  if r.exitCode == 124 then throw s!"{tag}: hpl timed out after {← stepLimit}s (lake test -- --step-timeout S)"
  return { exit := r.exitCode.toNat, lines := ((r.stderr.splitOn "\n").filter (!·.isEmpty)).toArray, stdout := r.stdout }

def emittedOnce (c : String) (n : Name) : M Unit := do
  let (k, own) := Harness.Drive.emittedCounts c (n.mangle "l_") n.toString
  unless k == 1 && own == 1 do throw s!"{n} defined {k} times, {own} by hpl"

def runBin (dir : FilePath) (v : String) (env : Array (String × Option String) := #[]) : M (String × String) := do
  let lim := toString (← runLimit)
  let r ← IO.Process.output { cmd := "timeout", args := #[lim, (dir / v).toString], env := #[("LEAN_BACKTRACE", some "0")] ++ env, stdin := .null }
  if r.exitCode != 0 then throw s!"{v} exited {r.exitCode}\n{tailOf r.stderr}"
  return (r.stdout, r.stderr)

def runExec (dir : FilePath) (v : String) (x : Exec) : M (String × String × Nat) := do
  let lim := toString (← runLimit)
  let envs : Array (String × Option String) := #[("LEAN_BACKTRACE", some "0")] ++ x.env.toArray.map fun kv =>
    match kv.splitOn "=" with
    | k :: r => (k, some ("=".intercalate r))
    | [] => (kv, none)
  let bin := (dir / v).toString
  let r ← if x.stdin.isNone && x.stack.isNone then
      IO.Process.output { cmd := "timeout", args := #[lim, bin] ++ x.args.toArray, env := envs, stdin := .null }
    else
      let pre := (x.stack.map (s!"ulimit -s {·}; ")).getD ""
      let redir := if x.stdin.isSome then " < \"$HPL_TEST_STDIN\"" else " < /dev/null"
      IO.Process.output { cmd := "timeout", args := #[lim, "sh", "-c", pre ++ "exec \"$0\" \"$@\"" ++ redir, bin] ++ x.args.toArray, env := envs.push ("HPL_TEST_STDIN", some (x.stdin.getD "/dev/null")), stdin := .null }
  if r.exitCode == 124 then throw s!"{v} timed out after {lim}s"
  return (r.stdout, r.stderr, r.exitCode.toNat)

def filtered (s : String) : List String :=
  (s.splitOn "\n").filter fun l => !(["blocks-held ", "inplace ", "rt-allocs ", "port-allocs ", "rt-str-inplace ", "rt-sarr-inplace "].any (l.startsWith ·))

def firstDiff (a b : List String) : String :=
  match (a.zip b).zipIdx.find? (fun ((x, y), _) => x != y) with
  | some ((x, y), i) => s!"line {i + 1}: lean '{x}', hpl '{y}'"
  | none => s!"lean {a.length} lines, hpl {b.length} lines"

def scopeMask (c f : String) : List Bool :=
  let blocks := !f.startsWith "fn:"
  let re := if blocks then f else dropS 3 f
  let rec go (ls : List String) (seen : Bool) (on : Bool) (acc : List Bool) : List Bool :=
    match ls with
    | [] => acc.reverse
    | l :: r =>
      let seen := seen || has l "generated by hpl"
      if !seen then go r seen false (false :: acc)
      else if blocks then
        if l.startsWith "/* hpl: " && l.endsWith " */" then
          go r seen (reFind re (String.ofList ((dropS 8 l).toList.dropLast.dropLast.dropLast))) (false :: acc)
        else go r seen on (on :: acc)
      else
        let head := !(cHead l).1.isEmpty && l.endsWith "{"
        let on := if head then reFind re l else on
        go r seen on (on :: acc)
  go (c.splitOn "\n") false false []

def mutateC (c re : String) (scope : Option String) (repl : String) : String :=
  let ls := c.splitOn "\n"
  let mask := match scope with | some f => scopeMask c f | none => ls.map fun _ => true
  "\n".intercalate ((ls.zip mask).map fun (l, m) => if m && reFind re l then reSub re repl l else l)

def sumCounts (ls res : List String) : Nat :=
  ls.foldl (fun acc l => if res.all (reFind · l) then acc + (match l.splitOn "\"count\":" with | _ :: r :: _ => (String.ofList (r.toList.takeWhile Char.isDigit)).toNat?.getD 0 | _ => 0) else acc) 0

def deleteMatches (res : List String) (txt : String) : String :=
  "\n".intercalate ((txt.splitOn "\n").map fun l => res.foldl (fun l re => if reFind re l then reDel re l else l) l)

def corpusLeanRes : List String := ["unique ", "@& ", "@\\[noinline\\] ", "^import Hpl.*"]

def corpusDiverged : IO (List String) := do
  return ((← IO.FS.readFile "tests/corpus/diverged.txt").splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)

def dropClose : List Char → Nat → List Char
  | [], _ => []
  | c :: r, d => if c == '(' then c :: dropClose r (d + 1) else if c == ')' then (if d == 1 then r else c :: dropClose r (d - 1)) else c :: dropClose r d

def dropUniqueParens (l : String) : String :=
  match l.splitOn "unique (" with
  | [] => l
  | h :: t => t.foldl (fun acc p => acc ++ String.ofList (dropClose p.toList 1)) h

def leanOnly (res : List String) (src : String) : String :=
  let ann := "\n".intercalate ((stripAttrs src).splitOn "\n" |>.map dropUniqueParens)
  let a := ann.splitOn "\n"
  let b := (deleteMatches res ann).splitOn "\n"
  "\n".intercalate ((a.zip b).filterMap fun (x, y) => if y.isEmpty && !x.isEmpty then none else some y)

def corpusLean : IO Unit := do
  let diverged ← corpusDiverged
  for e in (← FilePath.readDir "tests/corpus/annotated") do
    if e.fileName.endsWith ".lean" && !diverged.contains (e.path.fileStem.getD "") then
      let out := leanOnly corpusLeanRes (← IO.FS.readFile e.path)
      let dst : FilePath := "tests/corpus/lean" / e.fileName
      let same ← do
        if ← dst.pathExists then
          let old ← IO.FS.readFile dst
          pure (old == out)
        else pure false
      unless same do
        let tmp : FilePath := s!"{dst}.{← IO.monoNanosNow}.tmp"
        IO.FS.writeFile tmp out
        IO.FS.rename tmp dst

def fnBlocks (c re : String) : List String :=
  let rec go (ls : List String) (on : Bool) (acc : List String) : List String :=
    match ls with
    | [] => acc.reverse
    | l :: r =>
      if l.startsWith "/* hpl: " && l.endsWith " */" then
        go r (reFind re (String.ofList ((dropS 8 l).toList.dropLast.dropLast.dropLast))) acc
      else go r on (if on then l :: acc else acc)
  go ((c.splitOn "\n").dropWhile (!has · "generated by hpl")) false []

def fnHeads (c re : String) : List String :=
  let rec go (ls : List String) (on : Bool) (acc : List String) : List String :=
    match ls with
    | [] => acc.reverse
    | l :: r =>
      let head := !(cHead l).1.isEmpty && l.endsWith "{"
      let on := if head then reFind re l else on
      go r on (if on then l :: acc else acc)
  go ((c.splitOn "\n").dropWhile (!has · "generated by hpl")) false []

def fnHeaderSeen (c re : String) : Bool :=
  ((c.splitOn "\n").dropWhile (!has · "generated by hpl")).any fun l =>
    l.startsWith "/* hpl: " && l.endsWith " */" && reFind re (String.ofList ((dropS 8 l).toList.dropLast.dropLast.dropLast))

def cLines (c : String) (fn : Option String) : List String :=
  match fn with
  | none => c.splitOn "\n"
  | some f => if f.startsWith "fn:" then fnHeads c (dropS 3 f) else fnBlocks c f

def reCheck (re : String) : Option String :=
  let rec go : List Char → Option String
    | '\\' :: c :: r => if c.isAlpha && !['t', 'n', 'd', 'D', 's', 'S', 'w'].contains c then some s!"unsupported escape \\{c}" else go r
    | '(' :: '?' :: _ => some "unsupported group (?"
    | '{' :: _ => some "unsupported interval {"
    | _ :: r => go r
    | [] => none
  go re.toList

partial def winAt (res : List String) (ls : List String) (cs : Caps) (base : Nat := 1) : Bool :=
  match res with
  | [] => true
  | "…" :: rest =>
    winAt rest ls cs base || match ls with
      | _ :: t => winAt res t cs base
      | [] => false
  | p :: rest =>
    if p.startsWith "!" then
      let p' := dropS 1 p
      match ls with
      | l :: t => (reFindC p' l cs base).isNone && winAt rest t cs (base + groupsOf p')
      | [] => winAt rest [] cs (base + groupsOf p')
    else
    match ls with
    | l :: t => match reFindC p l cs base with
      | some c => winAt rest t c (base + groupsOf p)
      | none => false
    | [] => false

def occurrences (p : String) (line : String) : Nat :=
  let rec go : List Char → Nat → Nat
    | [], n => n
    | c :: r, n => go r (if reFind ("^" ++ p) (String.ofList (c :: r)) then n + 1 else n)
  go line.toList 0

def windowsAt (ls : List String) (res : List String) : Nat :=
  let rec go : List String → Nat → Nat
    | [], n => n
    | l :: r, n => go r (if winAt res (l :: r) noCaps then n + 1 else n)
  go ls 0

def windows (ls : List String) (res : List String) : Nat :=
  match res with
  | [p] =>
    if p.startsWith "#" then ls.foldl (fun n l => n + occurrences (dropS 1 p) l) 0
    else windowsAt ls res
  | _ => windowsAt ls res

def windowsS (ls : List String) (res : List String) (cs : Caps) (base : Nat) : Nat :=
  let rec go : List String → Nat → Nat
    | [], n => n
    | l :: r, n => go r (if winAt res (l :: r) cs base then n + 1 else n)
  go ls 0

def seedsOf (txt bre : String) (every : Bool) : Except String (List (Caps × Nat)) :=
  let ss := (txt.splitOn "\n").filterMap fun l => (reFindC bre l noCaps 1).map fun c => (c, 1 + groupsOf bre)
  if ss.isEmpty && !every then .error s!"bind: no line matches {bre}" else .ok (if every then ss else ss.take 1)

def textLines (s : String) : List String :=
  let ls := s.splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else ls

def selectLines (ls : List String) (last : Bool) : List String :=
  if last then
    let ls := if ls.getLast? == some "" then ls.dropLast else ls
    ls.drop (ls.length - 1)
  else ls

def cmatchOk (neg : Bool) (cnt : Option Cnt) (k : Nat) : Bool :=
  if neg then k == 0 else
  match cnt with
  | none => k ≥ 1
  | some (.exact n) => k == n
  | some (.atLeast n) => k ≥ n
  | some (.atMost n) => k ≤ n

def cmatchWhat (neg : Bool) (cnt : Option Cnt) : String :=
  if neg then "no line" else
  match cnt with
  | none => "a line"
  | some (.exact n) => s!"exactly {n} match(es)"
  | some (.atLeast n) => s!"at least {n} match(es)"
  | some (.atMost n) => s!"at most {n} match(es)"

def untilCut : List String → List String → List String
  | _, [] => []
  | [], _ => []
  | p :: ps, l :: ls => if reFind p l then (if ps.isEmpty then [l] else l :: untilCut ps ls) else l :: untilCut (p :: ps) ls

def filterOpts (ls : List String) (o : MOpts) : List String :=
  let ls := match o.«from» with
    | some fr => ls.dropWhile (!reFind fr ·)
    | none => ls
  let ls := if o.«until».isEmpty then ls else untilCut o.«until» ls
  match o.except with
  | some xr => ls.filter (!reFind xr ·)
  | none => ls

def uargsOf (flags rootArgs args : Array String) (fl : String) : Array String :=
  let bare := fl.trimAscii.startsWith "!"
  (if has fl "--decl" then (if bare then #[] else flags) else (if bare then rootArgs else args)) ++ (((fl.replace "!" "").splitOn " ").filter (!·.isEmpty)).toArray

private def stripSplit : List String → Option String × List String
  | "--split" :: k :: r => let (n, rest) := stripSplit r; (n <|> some k, rest)
  | w :: r => let (n, rest) := stripSplit r; (n, w :: rest)
  | [] => (none, [])

private def partNames (dir c : FilePath) : M (Array String) := do
  let stem := c.fileStem.getD ""
  let found ← Harness.Drive.listOf dir s!"{stem}.part" ".c"
  let parts := (Array.range found.size).map fun i => s!"{stem}.part{i + 1}.c"
  unless parts.qsort (· < ·) == found do throw s!"{c}: nonconsecutive parts {found}"
  return parts

private def checkSplit (dir startup whole : FilePath) (k : String) : M Unit := do
  let parts ← partNames dir startup
  if let some count := k.toNat? then
    unless parts.size == count do throw s!"--split {k}: found {parts.size} parts"
  let shared := hplMarkers (← IO.FS.readFile startup)
  let mut all := shared
  for name in parts do
    let markers := hplMarkers (← IO.FS.readFile (dir / name))
    unless shared.isPrefixOf markers do
      throw s!"--split {k}: {name} differs from the startup declarations: {firstDiff shared (markers.take shared.length)}"
    all := markers.drop shared.length ++ all
  let expected := (hplMarkers (← IO.FS.readFile whole)).mergeSort (· ≤ ·)
  let actual := all.mergeSort (· ≤ ·)
  unless expected == actual do throw s!"--split {k}: declarations differ from the unsplit file: {firstDiff expected actual}"

def underRun (f dir : FilePath) (flags rootArgs args : Array String) (tag fl : String) (fails : Bool) (other : Option String := none) (want : Option Nat := none) (own : Bool := false) : M Pipe := do
  let uc := dir / s!"{tag}.c"
  if let some o := other then stage dir (FilePath.mk o)
  let q ← pipe dir tag (#[other.getD f.toString] ++ (if own then #[] else #["-o", uc.toString]) ++ (if other.isSome then (fl.splitOn " ").filter (!·.isEmpty) |>.toArray else uargsOf flags rootArgs args fl))
  if let some k := want then
    unless q.exit == k do throw s!"hpl exits {q.exit} under {fl}, want {k}\n{tailOf ("\n".intercalate q.lines.toList)}"
    unless ← uc.pathExists do throw s!"hpl wrote no C under {fl}"
  else if fails then
    if q.exit == 0 then throw s!"hpl accepts it under {fl}"
    if ← uc.pathExists then throw s!"hpl refuses it under {fl}, but C written"
  else
    unless q.exit == 0 do throw s!"hpl refuses it under {fl} (exit {q.exit})\n{tailOf ("\n".intercalate q.lines.toList)}"
  return q

private def runtimeOf (c : FilePath) : M Hpl.Abi.Runtime := do
  let file := c.withExtension "hpli"
  let line ← (IO.FS.withFile file .read (·.getLine) : IO String)
  match Json.parse line >>= (·.getObjValAs? Hpl.Abi.Runtime "runtime") with
  | .ok rt => return rt
  | .error msg => throw s!"{file}: invalid runtime metadata: {msg}"

structure LinkInputs where
  reference : Array String := #[]
  compiled : Array String := #[]
  imports : Array String := #[]
  archive : Option String := none

private def linkObjects (src : Option FilePath) (inputs : LinkInputs) (paranoid : Bool) : M (Array String) := do
  let rt ← src.mapM runtimeOf
  let hpl := rt.any (·.name == "hpl")
  let libs := if src.isSome then inputs.compiled else inputs.reference
  let deps := if hpl then inputs.archive.toArray else inputs.imports
  let live := outDir / (if hpl then "live-hpl.a" else "live.a")
  let objs := (libs ++ deps).push live.toString
  if hpl || !paranoid then return objs
  let lib := (← proc "lean --print-prefix" "lean" #["--print-prefix"]).stdout.trimAscii.toString
  return objs.push s!"{lib}/lib/lean/libmimalloc_paranoid.a"

def profLines (f dir : FilePath) (tag : String) (args : Array String) (objs : LinkInputs) (trace : Bool) (plain : String) (x : Exec) : M (List String) := do
  let c := dir / s!"{tag}.c"
  let p ← pipe dir tag (#[f.toString, "-o", c.toString] ++ args ++ #[if trace then "--trace" else "--profile"])
  unless p.exit == 0 do throw s!"{tag}: hpl refuses it (exit {p.exit})\n{tailOf ("\n".intercalate p.lines.toList)}"
  discard <| proc s!"cc {tag}" "leanc" #["-O3", "-DHPL_PROFILE_WRAP", "-c", c.toString, "-o", (dir / s!"{tag}.o").toString]
  let inputs ← linkObjects (some c) objs true
  discard <| proc s!"link {tag}" "leanc" (#[(dir / s!"{tag}.o").toString] ++ inputs ++ #["-Wl,--wrap=lean_alloc_small_object_core", "-Wl,--wrap=lean_alloc_object", "-o", (dir / tag).toString])
  let out := dir / s!"{tag}.jsonl"
  let env := [s!"HPL_PROFILE={if trace then (dir / s!"{tag}.prof.jsonl").toString else out.toString}"] ++
    (if trace then [s!"HPL_TRACE={out.toString}", "HPL_TRACE_MIN=0"] else [])
  let (o, _, rc) ← runExec dir tag { x with env := x.env ++ env }
  unless rc == x.exit do throw s!"{tag}: exit {rc}, want {x.exit}"
  unless o == plain do throw s!"{tag}: the build changes the output: {firstDiff (plain.splitOn "\n") (o.splitOn "\n")}"
  return ((← IO.FS.readFile out).splitOn "\n")

def profEmit (f dir : FilePath) (tag : String) (args : Array String) (trace : Bool) : M (List String) := do
  let c := dir / s!"{tag}.c"
  let p ← pipe dir tag (#[f.toString, "-o", c.toString] ++ args ++ #[if trace then "--trace" else "--profile"])
  unless p.exit == 0 do throw s!"{tag}: hpl refuses it (exit {p.exit})\n{tailOf ("\n".intercalate p.lines.toList)}"
  return []

def matchFields (pats : List String) (fs : Array String) : Bool :=
  pats.length ≤ fs.size && (pats.zip fs.toList).all fun (p, x) => glob p x

def explains (lines : Array String) (es : Array (Name × Bool × List String × Option Nat)) : M Nat := do
  let recs := lines.filter (!·.startsWith "{") |>.map fun l => (l.splitOn "\t").toArray
  for (n, bound, fs, cnt) in es do
    let kind :: pats := fs | throw s!"{n}: explain needs a record kind"
    let hits := recs.filter fun r => r[0]? == some kind &&
      (if bound then (r[1]?.any (names n.toString)) && matchFields pats (r.extract 2 r.size) else matchFields pats (r.extract 1 r.size))
    let ok := match cnt with | some k => hits.size == k | none => hits.size ≥ 1
    unless ok do
      let near := (recs.filter (·[0]? == some kind)).toList.take 8 |>.map ("\t".intercalate ·.toList)
      throw s!"{n}: {hits.size} {kind} record(s) match {fs}{(cnt.map (s!", want {·}")).getD ", want at least 1"}; {kind} records:\n{"\n".intercalate near}"
  return es.size

def siteSum (ls : List String) (k : String) : Nat :=
  ls.foldl (fun a l =>
    let ws := ((l.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
    if ws[1]? == some "fn" then a + (ws.filterMap fun w => if w.startsWith (k ++ "=") then (dropS (k.length + 1) w).toNat? else none).foldl (· + ·) 0 else a) 0

def siteCheck (f dir : FilePath) (flags rootArgs args : Array String) (twin : Option FilePath) (keys : List String) : M String := do
  let some t := twin | throw "sites needs a twin clause"
  let a ← underRun f dir flags rootArgs args "sitesA" "--report" false none none true
  let b ← underRun t dir flags rootArgs args "sitesB" "--report" false none none true
  let la := textLines a.stdout
  let lb := textLines b.stdout
  let mut ws : List String := []
  for k in keys do
    let x := siteSum la k
    let y := siteSum lb k
    unless x ≤ y do throw s!"{k} sites {x} > the twin's {y}"
    ws := ws ++ [s!"{k} {x}≤{y}"]
  return s!"sites {", ".intercalate ws}"

def schemaCheck (ls : List String) : M String := do
  let mut recs : Array Json := #[]
  for l in ls do
    if l.startsWith "{" then
      match Json.parse l with
      | .ok j => recs := recs.push j
      | .error e => throw s!"explain record is not JSON ({e}): {l}"
  if recs.isEmpty then throw "explain --json: no records"
  let mut ids : List String := []
  for j in recs do
    let rec_ := str j "record"
    unless (rec_ == "var" || rec_ == "site") && has (str j "pos") ":" && !(str j "fn").isEmpty && !(str j "why").isEmpty do
      throw s!"explain record has a bad record, pos, fn or why: {j.compress}"
    if rec_ == "var" then
      let id := str j "id"
      unless ["unique", "shared", "borrowed"].contains (str j "state") && id == str j "fn" ++ "@" ++ dropS 2 (str j "node") ++ "." ++ str j "var" && (str j "var").startsWith "x_" do
        throw s!"explain var record has a bad state, id or var: {j.compress}"
      unless (str j "state" == "shared") == (j.getObjVal? "reason_id").isOk do throw s!"explain var record: reason_id iff shared fails: {j.compress}"
      ids := id :: ids
    else
      unless (str j "site").startsWith (str j "fn" ++ "#") && ["copy", "alloc", "count", "reuse"].contains (str j "may") do
        throw s!"explain site record has a bad site or may: {j.compress}"
      ids := str j "site" :: ids
  unless ids.eraseDups.length == ids.length do throw "explain --json: ids repeat"
  return s!"{recs.size} explain records well-formed"

def refusals (f dir : FilePath) (text : Pipe) (args : Array String) (rs : Array (Name × String × String × Option String × Option String × Option String)) : M Nat := do
  let p ← pipe dir "json" (#[f.toString, "--report", "--json"] ++ args)
  if p.exit == 0 then throw "accepted (--report --json)"
  let recs := p.lines.filterMap fun l => if l.startsWith "{\"fix\"" then (Json.parse l).toOption else none
  let got := (recs.map fun j => s!"{str j "id"} {str j "node"}").qsort (· < ·)
  let want := (rs.map fun (_, i, nd, _) => s!"{i} {nd}").qsort (· < ·)
  unless got == want do throw s!"diagnostics differ from the refuse clauses: got {got.toList}, want {want.toList}\n{tailOf ("\n".intercalate text.lines.toList)}"
  for j in recs do
    let fk := ((j.getObjVal? "fix").toOption.map (str · "kind")).getD ""
    unless str j "record" == "diag" && str j "severity" == "error" && has (str j "pos") ":" && !(str j "pos").endsWith ":?"
        && ["expr", "decl"].contains (str j "pos_kind") && !fk.isEmpty do
      throw s!"a record lacks pos or fix: {j.compress}"
  let nText := (text.lines.filter fun l => has l ": error[" && has l "; fix: ").size
  unless nText == recs.size do throw s!"{nText} text diagnostics, {recs.size} JSON records"
  for (n, i, nd, pos, other, msg) in rs do
    let some j := recs.find? fun j => str j "id" == i && str j "node" == nd | throw s!"{n}: no record {i} {nd}"
    if let some w := pos then
      let g := ":".intercalate ((str j "pos").splitOn ":" |>.drop 1)
      unless (w.splitOn "|").any (glob · g) do throw s!"{n}: {i} {nd} at {g} ({str j "pos_kind"}), want {w}"
    if let some o := other then
      let g := ((j.getObjVal? "other").toOption.map (str · "node")).getD ""
      unless !g.isEmpty && glob o g do throw s!"{n}: {i} {nd}: other site '{g}', want '{o}'"
    if let some m := msg then
      unless glob m (str j "msg") do throw s!"{n}: {i} {nd}: message '{str j "msg"}' does not match '{m}'"
  return recs.size

def buildRun (dir : FilePath) (objs : LinkInputs) (tag : String) : M (String × String) := do
  let c := dir / s!"{tag}.c"
  discard <| proc s!"cc {tag}" "leanc" #["-O3", "-c", c.toString, "-o", (dir / s!"{tag}.o").toString]
  let mut vobjs := #[(dir / s!"{tag}.o").toString]
  for name in ← partNames dir c do
    let pc := dir / name
    let po := pc.withExtension "o"
    discard <| proc s!"cc {name}" "leanc" #["-O3", "-c", pc.toString, "-o", po.toString]
    vobjs := vobjs.push po.toString
  let inputs ← linkObjects (some c) objs true
  discard <| proc s!"link {tag}" "leanc" (vobjs ++ inputs ++ #["-o", (dir / tag).toString])
  runBin dir tag

def execLabel (x : Exec) : String :=
  s!"args {x.args}{(x.stack.map (s!" stack {·}")).getD ""}{(x.stdin.map (s!" stdin {·}")).getD ""}{if x.env.isEmpty then "" else s!" env {x.env}"}"

def leanRef (f dir : FilePath) : M Unit := do
  discard <| proc "lean -c" "lean" #["-c", (dir / "ref.c").toString, f.toString] (← childEnv) (some (dir / "src"))

def differential (f dir : FilePath) (objs : LinkInputs) (vs : Array (String × FilePath)) (vigns : Array (String × String)) (igs : List String) (cfs : Array (List String × List String)) (xs : Array Exec) : M (String × String × String) := do
  let env ← childEnv
  discard <| proc "lean -c" "lean" #["-c", (dir / "ref.c").toString, f.toString] env (some (dir / "src"))
  let base := (vs.getD 0 ("hpl", dir / "hpl.c")).2
  let builds : Array (String × FilePath × Array String × List String) :=
    #[("ref", dir / "ref.c", #[], [])] ++ vs.map (fun (v, c) => (v, c, #[], [])) ++
    (cfs.zipIdx.map fun ((fl, e), i) => (s!"{if fl.contains "@paranoid" then "cfp" else "cf"}{i}", base, (((fl.filter (· != "@paranoid")).flatMap (·.splitOn " ")).filter (!·.isEmpty)).toArray, e))
  for (v, c, fl, _) in builds do
    let mut partObjs : Array String := #[]
    for s in ← partNames dir c do
      let po := dir / s!"{v}-{s}.o"
      discard <| proc s!"cc {s}" "leanc" (#["-O3"] ++ fl ++ #["-c", (dir / s).toString, "-o", po.toString])
      partObjs := partObjs.push po.toString
    discard <| proc s!"cc {v}" "leanc" (#["-O3"] ++ fl ++ #["-c", c.toString, "-o", (dir / s!"{v}.o").toString])
    let inputs ← linkObjects (if v == "ref" then none else some c) objs (!v.startsWith "cf" || v.startsWith "cfp")
    discard <| proc s!"link {v}" "leanc" (#[(dir / s!"{v}.o").toString] ++ partObjs ++ inputs ++ #["-o", (dir / v).toString])
  let mut first := ("", "")
  let mut nlines := 0
  for (x, k) in xs.zipIdx do
    let (ro, re, rc) ← runExec dir "ref" x
    unless rc == x.exit do throw s!"lean's build exits {rc} under {execLabel x}, want {x.exit}\n{tailOf re}"
    for e in x.errOnly do
      unless (re.splitOn "\n").any (reFind e) do throw s!"lean's build: no stderr line matches {e} under {execLabel x}\n{tailOf re}"
    if k == 0 then nlines := (ro.splitOn "\n").length - 1
    for (v, _, _, errs) in builds.extract 1 builds.size do
      let (ho, he, hc) ← runExec dir v x
      let drops : List String := igs ++ ((vigns.find? (·.1 == v)).map (·.2)).toList
      let ign : String → String := fun s => if drops.isEmpty then s else "\n".intercalate ((s.splitOn "\n").filter (fun l => !drops.any (reFind · l)))
      unless ign ro == ign ho do throw s!"{v}: outputs differ under {execLabel x}: {firstDiff ((ign ro).splitOn "\n") ((ign ho).splitOn "\n")}"
      if x.errOnly.isEmpty && !v.startsWith "under" then
        unless filtered (ign re) == filtered (ign he) do throw s!"{v}: stderr differs under {execLabel x}: {firstDiff (filtered (ign re)) (filtered (ign he))}"
      for e in x.errOnly do
        unless (he.splitOn "\n").any (reFind e) do throw s!"{v}: no stderr line matches {e} under {execLabel x}\n{tailOf he}"
      unless hc == rc do throw s!"{v}: exit code {hc} under {execLabel x}, lean's {rc}"
      if k == 0 then
        for e in errs do
          unless (he.splitOn "\n").any (reFind e) do throw s!"{v}: no stderr line matches {e}\n{tailOf he}"
      if v == (vs.getD 0 ("hpl", dir / "hpl.c")).1 then
        first := (ho, he)
        for re in x.out do
          unless (ho.splitOn "\n").any (reFind re) do throw s!"{v}: no stdout line matches {re} under {execLabel x}\n{tailOf ho}"
        for re in x.err do
          unless (he.splitOn "\n").any (reFind re) do throw s!"{v}: no stderr line matches {re} under {execLabel x}\n{tailOf he}"
  return (s!"{nlines} lines equal in {builds.size - 1} build(s), {xs.size} run(s)", first.1, first.2)

def counterSrc : AllocMetric → FilePath
  | .total => "tests" / "Harness" / "allocs.c"
  | _ => "tests" / "Harness" / "game" / "cascade.c"

def counterTag : AllocMetric → String
  | .total => "tot"
  | _ => "cas"

def wrapFlags (src : String) : Array String :=
  let names := ((src.splitOn "__wrap_").drop 1).map fun s => String.ofList (s.toList.takeWhile fun c => c.isAlphanum || c == '_')
  (names.eraseDups.filter (!·.isEmpty)).toArray.map ("-Wl,--wrap=" ++ ·)

def splitArgs (s : String) : Array String := ((s.splitOn " ").filter (!·.isEmpty)).toArray

def objOf (dir : FilePath) (v : String) (f : FilePath) : M FilePath := do
  let o := dir / s!"{v}.o"
  if ← o.pathExists then return o
  let c := dir / s!"{v}.c"
  unless ← c.pathExists do
    discard <| proc "lean -c" "lean" #["-c", c.toString, f.toString] (← childEnv) (some (dir / "src"))
  discard <| proc s!"cc {v}" "leanc" #["-O3", "-c", c.toString, "-o", o.toString]
  return o

def counterBin (dir : FilePath) (objs : LinkInputs) (f : FilePath) (lean : Bool) (m : AllocMetric) : M FilePath := do
  let v := if lean then "ref" else "hpl"
  let bin := dir / s!"{v}-{counterTag m}"
  if ← bin.pathExists then return bin
  let src := counterSrc m
  let co := dir / s!"counter-{counterTag m}.o"
  unless ← co.pathExists do
    discard <| proc s!"cc {src}" "leanc" #["-O2", "-c", src.toString, "-o", co.toString]
  let o ← objOf dir v f
  let inputs ← linkObjects (if lean then none else some (dir / s!"{v}.c")) objs false
  discard <| proc s!"link {v} {counterTag m}" "leanc" (#[o.toString, co.toString] ++ inputs ++ wrapFlags (← IO.FS.readFile src) ++ #["-o", bin.toString])
  return bin

def frameAllocs (err : String) : Array (Nat × Nat) :=
  ((err.splitOn "\n").filter (·.startsWith "game frame f=")).toArray.filterMap fun l =>
    let ws := l.splitOn " "
    let key (p : String) := (ws.find? (·.startsWith p)).bind fun w => (dropS p.length w).toNat?
    match key "f=", key "allocs=" with
    | some f, some a => some (f, a)
    | _, _ => none

def allocReading (m : AllocMetric) (err : String) : Except String Nat :=
  match m with
  | .total =>
    match ((err.splitOn "\n").filter (·.startsWith "allocs ")).head? >>= fun l => (dropS 7 l).trimAscii.toString.toNat? with
    | some n => .ok n
    | none => .error "no 'allocs N' line on stderr"
  | .peak k =>
    let fs := (frameAllocs err).filter (·.1 ≥ k)
    if fs.isEmpty then .error s!"no frame at or after {k} on stderr" else .ok (fs.foldl (fun a (_, x) => max a x) 0)
  | .frames =>
    let n := (frameAllocs err).size
    if n == 0 then .error "no frame line on stderr" else .ok n

def allocChecks (f dir : FilePath) (objs : LinkInputs) (als : Array (Name × List AllocTerm × String × Nat)) : M Nat := do
  let lim := toString (← runLimit)
  let cache ← IO.mkRef (#[] : Array ((Bool × String × String) × String × String))
  let run (lean : Bool) (m : AllocMetric) (args : String) : M (String × String) := do
    let key := (lean, counterTag m, args)
    if let some (_, r) := (← cache.get).find? (·.1 == key) then return r
    let bin ← counterBin dir objs f lean m
    let r ← IO.Process.output { cmd := "timeout", args := #[lim, bin.toString] ++ splitArgs args, stdin := .null }
    if r.exitCode != 0 then throw s!"{if lean then "lean" else "hpl"} binary under counter {counterTag m} with args '{args}' exited {r.exitCode}\n{tailOf r.stderr}"
    cache.modify (·.push (key, (r.stdout, r.stderr)))
    return (r.stdout, r.stderr)
  let mut n := 0
  for (nm, ts, rel, bound) in als do
    let mut v : Int := 0
    let mut shown := #[]
    for t in ts do
      let (out, err) ← run t.lean t.metric t.args
      let r ← match allocReading t.metric err with
        | .ok r => pure r
        | .error e => throw s!"{nm}: {if t.lean then "lean" else "hpl"} '{t.args}': {e}\n{tailOf err}"
      v := if t.neg then v - r else v + r
      shown := shown.push s!"{if t.neg then "-" else "+"}{if t.lean then "lean" else "hpl"}[{t.args}]={r}"
      unless t.lean do
        let (lo, _) ← run true t.metric t.args
        unless lo == out do throw s!"{nm}: outputs differ under args '{t.args}': {firstDiff (lo.splitOn "\n") (out.splitOn "\n")}"
    let ok : Bool := match rel with
      | "≥" => decide (v ≥ bound)
      | "within" => decide (v.natAbs ≤ bound)
      | _ => decide (v ≤ bound)
    unless ok do throw s!"{nm}: allocations {" ".intercalate shown.toList} = {v}, want {rel} {bound}"
    n := n + 1
  return n

def testImports (txt : String) : List String :=
  (txt.splitOn "\n").filterMap fun l =>
    if l.startsWith "import tests." then some ((dropS 13 l).trimAscii.toString.replace "." "/") else none

def libStem (m : String) : String := (m.splitOn "/").getLast!

partial def libOrder (seen : Array String) (m : String) : IO (Array String) := do
  if seen.contains m then return seen
  let mut s := seen
  for d in testImports (← IO.FS.readFile s!"tests/{m}.lean") do s ← libOrder s d
  return s.push m

def buildOleans (dir : FilePath) (input : String) : M (Array String) := do
  let mut libs := #[]
  for m in testImports input do libs ← libOrder libs m
  if libs.isEmpty then return libs
  extraPath.modify ((← IO.FS.realPath dir).toString :: ·)
  for m in libs do
    let o := dir / "tests" / s!"{m}.olean"
    IO.FS.createDirAll (o.parent.getD dir)
    discard <| proc s!"lean {m}" "lean" #["-o", o.toString, "-c", (dir / s!"{libStem m}.ref.c").toString, s!"tests/{m}.lean"] (← childEnv)
  return libs

def libC (dir : FilePath) (m : String) : IO String := do
  if m.contains '/' then return ← IO.FS.readFile m
  if m.endsWith ".out" then return ← IO.FS.readFile (dir / m)
  if m.endsWith ".hpli" then return ← IO.FS.readFile (if ← (dir / m).pathExists then dir / m else dir / s!"{(m.splitOn ".").head!}.hpl.hpli")
  if m.endsWith ".notes" then return ← IO.FS.readFile (dir / m)
  let fs ← dir.readDir
  let ns := (fs.map (·.fileName)).filter (fun n => n.startsWith s!"{m}.hpl" && n.endsWith ".c") |>.qsort (· < ·)
  return "".intercalate (← ns.toList.mapM fun (n : String) => IO.FS.readFile (dir / System.FilePath.mk n))

def matchCounts (dir : FilePath) (ls res : List String) (o : MOpts) : M (List Nat) := do
  match o.bind with
  | none => return [if o.sum then sumCounts ls res else windows ls res]
  | some (ev, file, bre) =>
    if let some e := reCheck bre then throw s!"bind {bre}: {e}"
    match seedsOf (← libC dir file) bre ev with
    | .ok ss => return ss.map fun (cs, b) => windowsS ls res cs b
    | .error e => throw e

def buildLibs (dir : FilePath) (libs : Array String) (fl : Array String) (inst : Bool) (ll : List String) (emit : Bool) : M LinkInputs := do
  let mut ro : Array String := #[]
  let mut ho : Array String := #[]
  for p in libs do
    let m := libStem p
    if ll.contains m then
      if emit then continue
      discard <| proc s!"cc {m}.ref" "leanc" #["-O3", "-c", (dir / s!"{m}.ref.c").toString, "-o", (dir / s!"{m}.ref.o").toString]
      ro := ro.push (dir / s!"{m}.ref.o").toString
      ho := ho.push (dir / s!"{m}.ref.o").toString
      continue
    let c := dir / s!"{m}.hpl.c"
    let x ← pipe dir s!"lib-{m}" (#[s!"tests/{p}.lean", "-o", c.toString, "--explain"] ++ fl)
    unless x.exit == 0 do throw s!"hpl refuses tests/{p}.lean (exit {x.exit})\n{tailOf ("\n".intercalate x.lines.toList)}"
    IO.FS.writeFile (dir / s!"{m}.notes") ("\n".intercalate x.lines.toList)
    let hp := dir / s!"{m}.hpl.hpli"
    if ← hp.pathExists then
      let i := dir / "hpli" / "tests" / s!"{p}.hpli"
      IO.FS.createDirAll (i.parent.getD dir)
      IO.FS.writeFile i (← IO.FS.readFile hp)
      if inst then IO.FS.writeFile (dir / "tests" / s!"{p}.hpli") (← IO.FS.readFile hp)
    if emit then continue
    discard <| proc s!"cc {m}.ref" "leanc" #["-O3", "-c", (dir / s!"{m}.ref.c").toString, "-o", (dir / s!"{m}.ref.o").toString]
    ro := ro.push (dir / s!"{m}.ref.o").toString
    let ns := ((← dir.readDir).map (·.fileName)).filter (fun n => n.startsWith s!"{m}.hpl" && n.endsWith ".c") |>.qsort (· < ·)
    for (n : String) in ns do
      let o := (dir / System.FilePath.mk n).withExtension "o"
      discard <| proc s!"cc {n}" "leanc" #["-O3", "-c", (dir / System.FilePath.mk n).toString, "-o", o.toString]
      ho := ho.push o.toString
  return { reference := ro, compiled := ho }

def twinRun (f dir : FilePath) (input : String) (res : List String) (tu : Option String) (eqs : List String) (_all rootArgs flags : Array String) (emit : Bool) : M FilePath := do
  let stem := f.fileName.getD "Twin.lean"
  let tdir := dir / "twin"
  let adir := tdir / "a"
  let bdir := tdir / "b"
  IO.FS.createDirAll adir
  IO.FS.createDirAll bdir
  let tsrc := deleteMatches res input
  if tsrc == input then throw "twin: the edit changed nothing"
  for l in tsrc.splitOn "\n" do
    for re in res do
      if reFind re l then throw s!"twin: the twin still matches {re}: {l}"
  IO.FS.writeFile (adir / stem) input
  IO.FS.writeFile (bdir / stem) tsrc
  let body (s : String) : List String :=
    let ls := (s.splitOn "\n").filter (!·.startsWith "import ")
    match ls.findIdx? (fun l => l.startsWith "def main" || l.startsWith "public def main") with
    | some i =>
      let blank := (ls.take i).reverse.findIdx? (·.isEmpty)
      match blank with
      | some k => ls.take (i - k)
      | none => ls.take i
    | none => ls
  let imps := ((input.splitOn "\n").filter (·.startsWith "import ")).eraseDups
  let eq := imps ++ ["namespace A"] ++ body input ++ ["end A", "namespace B"] ++ body tsrc ++ ["end B"] ++
    eqs
  IO.FS.writeFile (tdir / "Eq.lean") ("\n".intercalate eq)
  let env ← childEnv
  unless emit do discard <| proc "the annotated and edited types are rfl-equal" "lean" #[(tdir / "Eq.lean").toString] env
  for (v, d) in [("a", adir), ("b", bdir)] do
    let r ← IO.Process.output { cmd := "lean", args := #["-c", s!"../{v}.c", stem], env, stdin := .null, cwd := some d }
    unless r.exitCode == 0 do throw s!"lean -c of the {v} source exited {r.exitCode}\n{tailOf (r.stdout ++ r.stderr)}"
  unless (← IO.FS.readFile (tdir / "a.c")) == (← IO.FS.readFile (tdir / "b.c")) do throw "Lean's C differs with the edit"
  let ufl := (((tu.getD "").splitOn " ").filter (!·.isEmpty)).toArray
  for (v, d) in [("a", adir), ("b", bdir)] do
    let x ← pipe tdir s!"h{v}" (#[stem, "-o", s!"../{v}h.c"] ++ rootArgs ++ flags ++ ufl) (some d)
    unless x.exit == 0 do throw s!"hpl refuses the {v} source (exit {x.exit})\n{tailOf ("\n".intercalate x.lines.toList)}"
  unless (← IO.FS.readFile (tdir / "ah.c")) == (← IO.FS.readFile (tdir / "bh.c")) do throw s!"hpl's C differs with the edit under {tu.getD "no flags"}"
  return bdir / stem

def withoutRun (f dir : FilePath) (input : String) (res : List String) (tu : Option String) (rootArgs flags : Array String) : M Unit := do
  let stem := f.fileName.getD "Edit.lean"
  let edir := dir / "without"
  IO.FS.createDirAll edir
  let src := deleteMatches res input
  if src == input then throw "without: the edit changed nothing"
  IO.FS.writeFile (edir / stem) src
  let ufl := (((tu.getD "").splitOn " ").filter (!·.isEmpty)).toArray
  let out := (← IO.FS.realPath dir) / "without.hpl.c"
  let x ← pipe dir "without" (#[stem, "-o", out.toString] ++ rootArgs ++ flags ++ ufl) (some edir)
  unless x.exit == 0 do throw s!"hpl refuses the source without {res} (exit {x.exit})\n{tailOf ("\n".intercalate x.lines.toList)}"

def mutantCheck (dir : FilePath) (i : Nat) (mu : String × Option String × String × Option String) (src : FilePath) (base refOut : String) (objs : LinkInputs) (emit : Bool) : M Unit := do
  let c ← IO.FS.readFile src
  let (re, scope, repl, u) := mu
  if let some e := reCheck re then throw s!"mutant {re}: {e}"
  let ms := if re.isEmpty then c else mutateC c re scope repl
  if re.isEmpty then
    if u.isNone then throw "mutant \"\" needs under"
    if ms == base then throw s!"mutant under {u.getD ""}: the C is the default build's"
  else if ms == c then throw s!"mutant {re} changed nothing"
  let mc := dir / s!"mut{i}.c"
  IO.FS.writeFile mc ms
  if emit then return
  discard <| proc s!"cc mutant {i}" "leanc" #["-O3", "-c", mc.toString, "-o", (dir / s!"mut{i}.o").toString]
  let inputs ← linkObjects (some src) objs true
  discard <| proc s!"link mutant {i}" "leanc" (#[(dir / s!"mut{i}.o").toString] ++ inputs ++ #["-o", (dir / s!"mut{i}").toString])
  let lim := toString (← runLimit)
  let r ← IO.Process.output { cmd := "timeout", args := #[lim, (dir / s!"mut{i}").toString], env := #[("LEAN_BACKTRACE", some "0")], stdin := .null }
  if r.exitCode == 0 && r.stdout == refOut then throw s!"the mutant of {re} runs like the original"

def leanChild (f dir : FilePath) (run : Bool) (args : List String) : M String := do
  let a := #[toString (← fileLimit), "lean"] ++ (if run then #["--run"] else #[]) ++ #[f.toString] ++ args.toArray.map (·.replace "{dir}" dir.toString)
  let r ← IO.Process.output { cmd := "timeout", args := a, env := ← childEnv, stdin := .null }
  if r.exitCode != 0 then throw s!"lean {a.toList.drop 2} exited {r.exitCode}\n{tailOf (r.stdout ++ r.stderr)}"
  return r.stdout ++ r.stderr

def hplClause : ExpectClause → Bool
  | .budget .. | .child .. | .cmd .. | .libflags .. | .hpli | .src .. | .leanlib .. | .mutant .. | .twin .. | .without .. => false
  | .cmatch _ "msg" .. => false
  | _ => true

def escOut (s : String) : String :=
  ((s.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n"

private def oracleReport (ls : List String) : String :=
  let findings := ls.filter fun l =>
    ["bug", "mismatch", "leak"].any fun k => l.startsWith s!"oracle\t{k}\t"
  if findings.isEmpty then tailOf ("\n".intercalate ls) else
    let summary := ls.filter fun l => l.startsWith "oracle\tsummary\t" || l.startsWith "oracle\ttimes\t"
    "\n".intercalate (findings.take 18 ++ summary.take 2)

def agreeCheck (f dir : FilePath) (runtime : Array String) (i : Nat) (args : List String) (u st : Option String) : M String := do
  let (o, e, rc) ← runExec dir "hpl" { args }
  unless rc == 0 do throw s!"agree: hpl's binary exits {rc} under args {args}\n{tailOf e}"
  let np := (e.toList.filter (· == '\n')).length
  let fl := (((u.getD "").splitOn " ").filter (!·.isEmpty)).toArray
  let q ← pipe dir s!"agree{i}" (← withOracle (#[f.toString] ++ runtime ++ oracleMainArgs fl args)) (check := true)
  let ls := (q.lines.toList ++ [q.stdout]).flatMap (·.splitOn "\n")
  unless q.exit == 0 do throw s!"agree: leaner -T oracle of main {args} exits {q.exit}\n{oracleReport ls}"
  let some sm := ls.find? (·.startsWith "oracle\tsummary\t") | throw s!"agree: no oracle summary line for main {args}"
  let stages := oracleStages sm
  if let some re := st then
    unless reFind re (",".intercalate stages) do throw s!"agree: no stage of {stages} matches {re}"
  let mains := ls.filter (·.startsWith "oracle\tmain\t")
  let want := "out=" ++ escOut o
  let good := mains.filter fun l =>
    let fs := l.splitOn "\t"
    fs.getD 5 "" == want && (if np == 0 then !has (fs.getD 6 "") " panics=" else has (fs.getD 6 "" ++ " ") s!" panics={np} ")
  let shown := "\n".intercalate (mains.map fun l => String.ofList (l.toList.take 300))
  unless !stages.isEmpty && mains.length == stages.length && good.length == stages.length do
    throw s!"agree: {stages.length} stages, {mains.length} main records, {good.length} print what hpl's binary prints for main {args} ({np} panics)\n{tailOf shown}"
  return s!"main {" ".intercalate args} agrees at {stages.length} stages"

def testClause : ExpectClause → Bool
  | .budget .. => false
  | _ => true

structure Job where
  name : String
  f : FilePath
  dir : FilePath
  input : String
  env : Environment
  libs : Array String
  ds : Array (Name × List ExpectClause)
  cls : List ExpectClause
  emit : Bool

namespace Job

def c (j : Job) : FilePath := j.dir / "hpl.c"
def roots (j : Job) := j.ds.filter (·.2.contains .decl) |>.map (·.1)
def emitted (j : Job) := j.ds.filter (fun (_, cs) => cs.contains .decl || cs.contains .emitted) |>.map (·.1)
private def usesLeanRuntime : ExpectClause → Bool
  | .leanlib _ => true
  | .allocs ts _ _ => ts.any (!·.lean)
  | .cmatch _ s _ _ _ _ _ _ => s == "prof" || s == "trace"
  | _ => false

def flags (j : Job) :=
  let args := (j.cls.toArray.flatMap fun | .flags a => a.toArray | _ => #[]).map (·.replace "{dir}" j.dir.toString)
  if !args.contains "--runtime" && j.cls.any usesLeanRuntime then #["--runtime", "lean"] ++ args else args
def runtimeFlags (j : Job) :=
  (j.flags.zip (j.flags.drop 1)).foldl (fun r (k, v) => if k == "--runtime" then #["--runtime", v] else r) #[]
def libflags (j : Job) :=
  j.runtimeFlags ++ (j.cls.toArray.flatMap fun | .libflags a => a.toArray | _ => #[]).map (·.replace "{dir}" j.dir.toString)
def rs (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .refuse i nd p o m => some (n, i, nd, p, o, m) | _ => none
def es (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .explain b fs c => some (n, b, fs, c) | _ => none
def cm (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .cmatch ng "c" la res fn u cnt o => some (n, ng, la, res, fn, u, cnt, o) | _ => none
def rcm (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .cmatch ng s la res _ u cnt _ => if s == "out" || s == "err" then some (n, ng, s, la, res, u, cnt) else none | _ => none
def hm (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .cmatch ng s la res _ u cnt o => if s == "out" || s == "err" || s == "c" || s == "msg" then none else some (n, ng, s, la, res, u, cnt, o) | _ => none
def mcm (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .cmatch ng "msg" la res _ _ cnt _ => some (n, ng, la, res, cnt) | _ => none
def kids (j : Job) := j.ds.flatMap fun (_, cs) => cs.toArray.filterMap fun | .child r a => some (r, a) | _ => none
def twins (j : Job) := j.cls.toArray.filterMap fun | .twin r u => some (r, u) | _ => none
def shs (j : Job) := j.cls.toArray.filterMap fun | .sh c => some c | _ => none
def siteKeys (j : Job) := j.cls.toArray.filterMap fun | .sites ks => some ks | _ => none
def muts (j : Job) := j.cls.toArray.filterMap fun | .mutant r s w u => some (r, s, w, u) | _ => none
def sames (j : Job) := j.cls.toArray.filterMap fun | .samec r w u => some (r, w, u) | _ => none
def exceeds (j : Job) := j.cls.toArray.filterMap fun | .exceeds r a b => some (r, a, b) | _ => none
def cnts (j : Job) := j.cls.toArray.filterMap fun | .counts a au e b bu => some (a, au, e, b, bu) | _ => none
def smallers (j : Job) := j.cls.toArray.filterMap fun | .smaller n d t => some (n, d, t) | _ => none
def oms (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .objm ng re tool u => some (n, ng, re, tool, u) | _ => none
def vlist (j : Job) : List String := j.cls.filterMap fun | .variant fl _ _ => some fl | _ => none
def vexits (j : Job) : Array (String × Nat) := (j.cls.filterMap fun | .variant fl _ (some k) => some (fl, k) | _ => none).toArray
def cmds (j : Job) := j.cls.toArray.filterMap fun | .cmd a k => some (a, k) | _ => none
def ulist (j : Job) : List String := j.oms.toList.filterMap fun (_, _, _, _, u) => u
def vars (j : Job) := (j.vlist ++ j.ulist).eraseDups.toArray
def igs (j : Job) : List String := j.cls.flatMap fun | .ignore r => r | _ => []
def vign (j : Job) := (j.cls.filterMap fun | .variant fl (some r) _ => some (fl, r) | _ => none).toArray
def als (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .allocs ts r b => some (n, ts, r, b) | _ => none
def ors (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .oracle res ofl u cnt => some (n, res, ofl, u, cnt) | _ => none
def ags (j : Job) := j.cls.toArray.filterMap fun | .agree a u st => some (a, u, st) | _ => none
def xs (j : Job) : Array Exec := (if j.cls.contains .run then #[({} : Exec)] else #[]) ++ j.cls.toArray.filterMap fun | .exec x => some x | _ => none
def cfs (j : Job) := j.cls.toArray.filterMap fun | .cflags fl e => some (fl, e) | _ => none
def fls (j : Job) := j.ds.flatMap fun (n, cs) => cs.toArray.filterMap fun | .fail res => some (n, res) | _ => none
def rootArgs (j : Job) := j.roots.flatMap fun n => #["--decl", n.toString]
def args (j : Job) := j.rootArgs ++ j.flags
def refuses (j : Job) : Bool := !j.rs.isEmpty
def runs (j : Job) : Bool := !j.xs.isEmpty && j.rs.isEmpty
def onlyOracle (j : Job) : Bool :=
  !j.ors.isEmpty && j.emitted.isEmpty && j.xs.isEmpty && j.cm.isEmpty && j.hm.isEmpty && j.rcm.isEmpty && j.es.isEmpty && j.rs.isEmpty && j.als.isEmpty && j.vars.isEmpty && j.cfs.isEmpty && j.fls.isEmpty

end Job

structure Run where
  parts : Array String := #[]
  vbuilds : Array (String × FilePath) := #[]
  vnames : Array (String × String) := #[]
  vigns : Array (String × String) := #[]
  ufiles : Array (String × FilePath) := #[]
  under : Array (String × FilePath) := #[]
  objs : LinkInputs := {}
  bin : Option (String × String) := none
  twinF : Option FilePath := none

abbrev R := ReaderT Job (StateT Run M)

def part (s : String) : R Unit := modify fun r => { r with parts := r.parts.push s }

def runCmds (late : Bool) : R Unit := do
  let j ← read
  for ((argv, ex), k) in j.cmds.zipIdx do
    if argv.any (·.contains "hpl.c") == late then
      let a := argv.map fun s => (s.replace "{dir}" j.dir.toString).replace "{ref}" (j.dir / "ref.c").toString
      if argv.any (·.contains "{ref}") then
        let rc := j.dir / "ref.c"
        unless ← rc.pathExists do discard <| proc "lean -c" "lean" #["-c", rc.toString, j.f.toString] (← childEnv)
      let r ← IO.Process.output { cmd := "timeout", args := #[toString (← stepLimit)] ++ a.toArray, env := ← childEnv, stdin := .null }
      IO.FS.writeFile (j.dir / s!"cmd{k}.out") (r.stdout ++ r.stderr)
      unless r.exitCode == ex.toUInt32 do throw s!"{" ".intercalate a} exits {r.exitCode}, want {ex}\n{tailOf (r.stdout ++ r.stderr)}"

def stepLean : R (Option String) := do
  let j ← read
  let objs ← buildLibs j.dir j.libs j.libflags (j.cls.contains .hpli) (j.cls.flatMap fun | .leanlib l => l | _ => []) j.emit
  modify fun r => { r with objs }
  let mut kout := ""
  for (run, a) in j.kids do
    unless j.emit && !run do kout := kout ++ (← leanChild j.f j.dir run a)
  unless j.emit do runCmds false
  for (n, ng, la, res, cnt) in j.mcm do
    if j.emit then continue
    for re in res do
      if let some e := reCheck re then throw s!"{n}: {re}: {e}"
    let k := windows (selectLines (kout.splitOn "\n") la) res
    unless cmatchOk ng cnt k do throw s!"{n}: lean's output has {k} match(es) of {res}, want {cmatchWhat ng cnt}"
  if j.cls.any hplClause then return none
  return some s!"{j.kids.size} lean runs, {j.mcm.size} output patterns"

def stepRefusalChecks : R (Option String) := do
  let j ← read
  unless j.fls.isEmpty || j.emit do
    let fc := j.dir / "fail.c"
    let x ← pipe j.dir "fail" (#[j.f.toString, "-o", fc.toString] ++ j.flags)
    if x.exit == 0 then throw s!"hpl accepts the module; its fail clauses want {(j.fls.map (·.1)).toList} refused"
    if ← fc.pathExists then throw "hpl refuses the module but wrote C"
    for (n, res) in j.fls do
      for re in res do
        unless x.lines.any (fun l => has l n.toString && reFind re l) do
          throw s!"{n}: no hpl line names it and matches {re}\n{tailOf ("\n".intercalate x.lines.toList)}"
  if j.emitted.isEmpty && !j.fls.isEmpty && j.xs.isEmpty then return some s!"{j.fls.size} refusals with the expected message and no C"
  return none

def stepHpl : R Pipe := do
  let j ← read
  let t0 ← IO.monoMsNow
  let p ← pipe j.dir "hpl" (#[j.f.toString, "-o", j.c.toString] ++ j.args) (gib := j.cls.findSome? fun | .memcap g => some g | _ => none)
  if let some w := j.cls.findSome? (fun | .within n => some n | _ => none) then
    let ms := (← IO.monoMsNow) - t0
    unless j.emit || ms ≤ w * 1000 do throw s!"hpl took {ms / 1000} s, over the {w} s of the within clause"
  return p

def stepEmitted (p : Pipe) : R String := do
  let j ← read
  unless p.exit == 0 do throw s!"hpl refuses it (exit {p.exit})\n{tailOf ("\n".intercalate p.lines.toList)}"
  let txt ← IO.FS.readFile j.c
  unless j.emit do for n in j.emitted do emittedOnce txt n
  part s!"{j.emitted.size} emitted"
  return txt

def stepUnders : R Unit := do
  let j ← read
  let f := j.f
  let dir := j.dir
  let failFls := j.cm.filterMap fun (_, _, _, _, _, u, _, o) => if o.fails then u else none
  let mut under := (← get).under
  let mut vbuilds := (← get).vbuilds
  let mut vnames := (← get).vnames
  let mut vigns := (← get).vigns
  let mut ufiles := (← get).ufiles
  for fl in j.vars ++ (j.sames.toList.map (·.2.2)) ++ (j.muts.toList.filterMap (·.2.2.2)) ++ (j.exceeds.toList.flatMap fun (_, a, b) => a.toList ++ [b]) ++ (j.cnts.toList.flatMap fun (_, au, _, _, bu) => au.toList ++ bu.toList) ++ (j.cm.filterMap fun (_, _, _, _, _, u, _, o) => if o.«of».isSome then none else u) do
    if (under.find? (·.1 == fl)).isNone then
      let uc := dir / s!"under{under.size}.c"
      discard <| underRun f dir j.flags j.rootArgs j.args s!"under{under.size}" fl (failFls.contains fl) none ((j.vexits.find? (·.1 == fl)).map (·.2))
      under := under.push (fl, uc)
      ufiles := ufiles.push (fl, uc)
      if j.vars.contains fl then
        vbuilds := vbuilds.push (s!"under{under.size - 1}", uc)
        vnames := vnames.push (fl, s!"under{under.size - 1}")
        if let some (_, r) := j.vign.find? (·.1 == fl) then vigns := vigns.push (s!"under{under.size - 1}", r)
        let (split?, args) := stripSplit (uargsOf j.flags j.rootArgs j.args fl).toList
        if let some k := split? then
          let utag := s!"unsplit{under.size - 1}"
          discard <| underRun f dir #[] #[] args.toArray utag "" false
          unless j.emit do checkSplit dir uc (dir / s!"{utag}.c") k
  modify fun r => { r with under, vbuilds, vnames, vigns, ufiles }

def underText (what : String) (txt : String) (fl : Option String) : R String := do
  match fl with
  | none => pure txt
  | some f => match (← get).under.find? (·.1 == f) with
    | some (_, uc) => IO.FS.readFile uc
    | none => throw s!"{what}: no run under {f}"

def stepSameC (txt : String) : R Unit := do
  let j ← read
  for (re, w, fl) in j.sames do
    if let some e := reCheck re then unless re.isEmpty do throw s!"samec {re}: {e}"
    let some (_, uc) := (← get).under.find? (·.1 == fl) | throw s!"samec: no run under {fl}"
    let ut ← IO.FS.readFile uc
    let a := if re.isEmpty then txt else mutateC txt re none w
    let b := if re.isEmpty then ut else mutateC ut re none w
    unless a == b do throw s!"the C under {fl} differs from the base C beyond {re} -> {w}: {firstDiff (a.splitOn "\n") (b.splitOn "\n")}"
  unless j.sames.isEmpty do part s!"{j.sames.size} equal-C checks"

def stepExceeds (txt : String) : R Unit := do
  let j ← read
  for (re, a, b) in j.exceeds do
    if let some e := reCheck re then throw s!"exceeds {re}: {e}"
    let cnt (t : String) : Nat := ((t.splitOn "\n").filter (reFind re)).length
    let ka := cnt (← underText "exceeds" txt a)
    let kb := cnt (← underText "exceeds" txt (some b))
    unless ka > kb do throw s!"{ka} lines match {re} under {a.getD "the base flags"}, not more than the {kb} under {b}"
  unless j.exceeds.isEmpty do part s!"{j.exceeds.size} count comparisons"

def stepWithout : R Unit := do
  let j ← read
  if let some (wres, wu) := (j.cls.toArray.filterMap fun | .without r u => some (r, u) | _ => none)[0]? then
    withoutRun j.f j.dir j.input wres wu j.rootArgs j.flags
    part "1 edited build"

def stepCounts (txt : String) : R Unit := do
  let j ← read
  for (ra, au, eq, rb, bu) in j.cnts do
    for re in [ra, rb] do
      if let some e := reCheck re then throw s!"counts {re}: {e}"
    let cnt (re t : String) : Nat := ((t.splitOn "\n").filter (reFind re)).length
    let ka := cnt ra (← underText "counts" txt au)
    let kb := cnt rb (← underText "counts" txt bu)
    unless (if eq then ka == kb else ka > kb) do throw s!"{ka} lines match {ra} under {au.getD "the base flags"}, {if eq then "not the" else "not more than the"} {kb} matching {rb} under {bu.getD "the base flags"}"
  unless j.cnts.isEmpty do part s!"{j.cnts.size} count relations"

def stepCPatterns (txt : String) : R Unit := do
  let j ← read
  let mut ofc : Array (String × String × FilePath) := #[]
  for (n, ng, la, res, fn, u, cnt, o) in j.cm do
    if j.emit && o.lib.isSome then continue
    for re in res do
      if let some e := reCheck re then throw s!"{n}: {re}: {e}"
    let txt ← match o.lib with
      | some lib => libC j.dir lib
      | none =>
      match o.«of» with
      | some "lean" =>
        let rc := j.dir / "ref.c"
        unless ← rc.pathExists do leanRef j.f j.dir
        IO.FS.readFile rc
      | some other =>
        let fl := u.getD ""
        match ofc.find? (fun x => x.1 == other && x.2.1 == fl) with
        | some (_, _, uc) => IO.FS.readFile uc
        | none =>
          let tag := s!"cof{ofc.size}"
          discard <| underRun j.f j.dir j.flags j.rootArgs j.args tag fl false (some other)
          let uc := j.dir / s!"{tag}.c"
          ofc := ofc.push (other, fl, uc)
          IO.FS.readFile uc
      | none =>
      match u with
      | none => pure txt
      | some fl =>
        let uc := ((← get).under.find? (·.1 == fl)).get!.2
        if ← uc.pathExists then IO.FS.readFile uc else pure ""
    if j.emit then continue
    if fn.isSome && (cLines txt fn).all (·.trimAscii.isEmpty) then
      if fn.any fun f => !f.startsWith "fn:" && fnHeaderSeen txt f then
        throw s!"{n}: the body of the function matching {fn.getD ""} was deleted as unreferenced (only its header is in the C); name the function that runs"
      throw s!"{n}: no function matching {fn.getD ""} in the C"
    let ls := selectLines (filterOpts (cLines txt fn) o) la
    for k in ← matchCounts j.dir ls res o do
      unless cmatchOk ng cnt k do
        throw s!"{n}: C has {k} match(es) of {res}, want {cmatchWhat ng cnt}{(fn.map (s!" in {·}")).getD ""}{(u.map (s!" under {·}")).getD ""}"
  part s!"{j.cm.size} C patterns"

def stepAccepted (p : Pipe) : R Unit := do
  let txt ← stepEmitted p
  stepUnders
  unless (← read).emit do
    stepSameC txt
    stepExceeds txt
  stepWithout
  unless (← read).emit do stepCounts txt
  stepCPatterns txt

def stepRefused (p : Pipe) : R Unit := do
  let j ← read
  if p.exit == 0 then throw "accepted"
  if ← j.c.pathExists then throw "refused, but C written"
  unless j.emit do part s!"{← refusals j.f j.dir p j.args j.rs} refusals as expected"

def stepExplain : R Unit := do
  let j ← read
  unless j.es.isEmpty do
    let x ← pipe j.dir "explain" (#[j.f.toString, "-o", (j.dir / "explain.c").toString, "--explain"] ++ j.args)
    if j.rs.isEmpty && x.exit != 0 then throw s!"leaner --explain refuses it (exit {x.exit})\n{tailOf ("\n".intercalate x.lines.toList)}"
    unless j.emit do part s!"{← explains x.lines j.es} explain expectations"

def stepOracles : R Unit := do
  let j ← read
  if j.emit then return
  for (n, res, ofl, u, cnt) in j.ors do
    let bare := u.any (·.startsWith "!")
    let fl := (((u.map (·.dropPrefix "!" |>.toString)).map (·.splitOn " ")).getD []).filter (!·.isEmpty) |>.toArray
    let x ← pipe j.dir "oracle" (← withOracle (#[ofl.getD j.f.toString] ++ (if bare || ofl.isSome then #[] else j.flags) ++ #["-T", "oracle"] ++ fl)) (check := true)
    let ls := (x.lines.toList ++ [x.stdout]).flatMap (·.splitOn "\n")
    unless x.exit == 0 || fl.any (·.startsWith "plant=") do throw s!"{n}: leaner -T oracle exits {x.exit}\n{oracleReport ls}"
    if cnt.isSome then
      let k := windows ls res
      unless cmatchOk false cnt k do throw s!"{n}: oracle has {k} match(es) of {res}, want {cmatchWhat false cnt}\n{oracleReport ls}"
    else
    for re in res do
      unless ls.any (reFind re) do throw s!"{n}: no oracle line matches {re}\n{oracleReport ls}"
  unless j.rcm.isEmpty || j.runs do throw "output clauses need a run clause"
  unless j.ags.isEmpty || j.runs do throw "agree needs a run clause"
  unless j.ors.isEmpty do part s!"{j.ors.size} oracle runs"

def stepObjs : R Unit := do
  let j ← read
  if j.emit || (!j.runs && j.als.isEmpty) then return
  let env := j.env
  let modIdx : Std.HashMap Name Nat := env.header.moduleNames.zipIdx.foldl (fun s (n, i) => s.insert n i) {}
  let progMods : Std.HashSet Name := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := env.imports.filterMap fun i => if i.module == `Leaner.Annot.Expect then none else some i.module
    while h : todo.size > 0 do
      let m := todo.back
      todo := todo.pop
      if seen.contains m then continue
      seen := seen.insert m
      if let some i := modIdx[m]? then
        todo := todo ++ ((env.header.moduleData[i]?).map (·.imports.map (·.module))).getD #[]
    return seen
  let ir := (← IO.currentDir) / ".lake" / "build" / "ir"
  let imports ← (env.allImportedModuleNames.filter progMods.contains).filterMapM fun m => do
    let o := modToFilePath ir m "c.o.export"
    if ← o.pathExists then return some o
    let src := modToFilePath ir m "c"
    if ← src.pathExists then
      let out := j.dir / s!"{m}.lib.o"
      unless ← out.pathExists do discard <| proc s!"cc {m}" "leanc" #["-O3", "-c", src.toString, "-o", out.toString]
      return some out
    return none
  if imports.isEmpty then return
  let archive ← Harness.Drive.arch j.dir "imports.a" imports (thin := true)
  modify fun r => { r with objs := { r.objs with imports := imports.map (·.toString), archive := some archive.toString } }

def stepAllocs : R Unit := do
  let j ← read
  if j.emit then
    if j.rs.isEmpty && !j.als.isEmpty then
      unless ← (j.dir / "ref.c").pathExists do leanRef j.f j.dir
    return
  if j.rs.isEmpty && !j.als.isEmpty then
    part s!"{← allocChecks j.f j.dir (← get).objs j.als} allocation bounds"

def stepMutants (ho : String) : R Unit := do
  let j ← read
  for (mu, k) in j.muts.zipIdx do
    let mc ← match mu.2.2.2 with
      | some fl => match (← get).ufiles.find? (·.1 == fl) with
        | some (_, uc) => pure uc
        | none => throw s!"mutant: no run under {fl}"
      | none => pure j.c
    mutantCheck j.dir k mu mc (← IO.FS.readFile j.c) ho (← get).objs j.emit

def stepSizes : R Unit := do
  let j ← read
  if j.emit then return
  for (nu, de, than) in j.smallers do
    let other ← match than with
      | none => pure "ref"
      | some fl => match (← get).vnames.find? (·.1 == fl) with
        | some (_, v) => pure v
        | none => throw s!"smaller: no variant {fl}"
    let sz (v : String) : IO Nat := do return (← (j.dir / v).metadata).byteSize.toNat
    let (a, b) := (← sz "hpl", ← sz other)
    unless a * de < b * nu do throw s!"the executable is {a} bytes, not under {nu}/{de} of {(than.getD "Lean's")} ({b} bytes)"

def stepObjPatterns : R Unit := do
  let j ← read
  if j.emit then return
  for (n, ng, re, tool, u) in j.oms do
    let st ← get
    let v : String := match u with
      | none => "hpl"
      | some fl => ((st.vnames.find? fun (p : String × String) => p.1 == fl).map fun (p : String × String) => p.2).getD "hpl"
    let ws := (tool.splitOn " ").filter (!·.isEmpty)
    let some cmd := ws.head? | throw s!"{n}: obj: no tool"
    let src : FilePath := ((st.vbuilds.find? fun (p : String × FilePath) => p.1 == v).map fun (p : String × FilePath) => p.2).getD j.c
    let plain := j.dir / s!"{v}.plain.o"
    discard <| proc s!"cc {v} without LTO" "leanc" #["--plain", "-O3", "-c", src.toString, "-o", plain.toString]
    let o ← proc s!"{tool} {v}.plain.o" cmd ((ws.drop 1).toArray ++ #[plain.toString])
    let found := (o.stdout.splitOn "\n").any (reFind re)
    unless found != ng do throw s!"{n}: {tool} of {v}.o {if ng then "has" else "lacks"} a line matching {re}{(u.map (s!" under {·}")).getD ""}"
  unless j.oms.isEmpty do part s!"{j.oms.size} object patterns"

def stepAgree : R Unit := do
  let j ← read
  if j.emit then return
  for ((a, u, st), i) in j.ags.zipIdx do part (← agreeCheck j.f j.dir j.runtimeFlags i a u st)

def stepBinaryOutput (ho he : String) : R Unit := do
  let j ← read
  let mut ubins : Array (String × String × String) := #[]
  for (n, ng, s, la, res, u, cnt) in j.rcm do
    for re in res do
      if let some e := reCheck re then throw s!"{n}: {re}: {e}"
    let (ho, he) ← match u with
      | none => pure (ho, he)
      | some fl =>
        match ubins.find? (·.1 == fl) with
        | some (_, a, b) => pure (a, b)
        | none =>
          let tag := s!"ubin{ubins.size}"
          discard <| underRun j.f j.dir j.flags j.rootArgs j.args tag fl false
          let (a, b) ← if j.emit then pure ("", "") else buildRun j.dir (← get).objs tag
          ubins := ubins.push (fl, a, b)
          pure (a, b)
    if j.emit then continue
    let ls := selectLines ((if s == "out" then ho else he).splitOn "\n") la
    let k := windows ls res
    unless cmatchOk ng cnt k do throw s!"{n}: the binary's {s} has {k} match(es) of {res}, want {cmatchWhat ng cnt}"
  unless j.rcm.isEmpty do part s!"{j.rcm.size} output patterns"

def stepRun : R Unit := do
  let j ← read
  unless j.runs do return
  let st ← get
  let (msg, ho, he) ← if j.emit then do leanRef j.f j.dir; pure ("", "", "") else differential j.f j.dir st.objs st.vbuilds st.vigns j.igs j.cfs j.xs
  modify fun r => { r with bin := some (ho, he) }
  stepMutants ho
  stepSizes
  unless j.smallers.isEmpty do part s!"{j.smallers.size} size bounds"
  unless j.muts.isEmpty do part s!"{j.muts.size} mutants detected"
  part msg
  stepObjPatterns
  stepAgree
  stepBinaryOutput ho he

def stepTwin : R Unit := do
  let j ← read
  if let some (tres, tu) := j.twins[0]? then
    unless j.rs.isEmpty do throw "a twin needs a file hpl accepts"
    let env := j.env
    let tyFree (n : Name) : Bool := match env.find? n with
      | some ci => !(ci.type.getUsedConstants.any fun c => (env.getModuleIdxFor? c).isNone)
      | none => true
    let eqs := (j.roots.filter tyFree).toList.map fun n => match env.find? n with
      | some (.defnInfo d) =>
        if d.value.getUsedConstants.any (fun c => match c with | .str _ s => ["brecOn", "rec", "fix", "binductionOn"].contains s | _ => false)
        then s!"example : type_of% @A.{n} = type_of% @B.{n} := rfl"
        else s!"example : @A.{n} = @B.{n} := rfl"
      | _ => s!"example : type_of% @A.{n} = type_of% @B.{n} := rfl"
    let t ← twinRun j.f j.dir j.input tres tu eqs (j.flags ++ j.rootArgs) j.rootArgs j.flags j.emit
    modify fun r => { r with twinF := some t }
    part "1 twin"

def stepSites : R Unit := do
  let j ← read
  unless j.emit || j.siteKeys.isEmpty do
    unless j.rs.isEmpty do throw "sites needs a file hpl accepts"
    for ks in j.siteKeys do part (← siteCheck j.f j.dir j.flags j.rootArgs j.args (← get).twinF ks)

def stepSchema : R Unit := do
  let j ← read
  if j.cls.contains .schema && !j.emit then
    unless j.rs.isEmpty do throw "schema needs a file hpl accepts"
    let q ← underRun j.f j.dir j.flags j.rootArgs j.args "schema" "--explain --json" false none none true
    part (← schemaCheck (textLines q.stdout))

def stepHplOutput (hp : Option Pipe) : R Unit := do
  let j ← read
  unless j.hm.isEmpty do
    unless j.rs.isEmpty do throw "hpl output clauses need a file hpl accepts"
    let some p := hp | throw "hpl output clauses need an hpl build"
    let f := j.f
    let dir := j.dir
    let mut hunder : Array (String × Bool × Option String × Bool × Bool × Pipe) := #[]
    let mut profs : Array (String × List String) := #[]
    for (n, ng, s, la, res, u, cnt, o) in j.hm do
      for re in res do
        if let some e := reCheck re then throw s!"{n}: {re}: {e}"
      let fl := u.getD ""
      let tw := o.lib == some "twin"
      let own := s == "hout" && (fl.splitOn " ").contains "--explain"
      let q ← if u.isNone && o.«of».isNone && !tw then pure p else
        match hunder.find? (fun x => x.1 == fl && x.2.1 == o.fails && x.2.2.1 == o.«of» && x.2.2.2.1 == tw && x.2.2.2.2.1 == own) with
        | some (_, _, _, _, _, q) => pure q
        | none =>
          let src ← if tw then (match (← get).twinF with | some t => pure t | none => throw s!"{n}: lib \"twin\" needs a twin clause") else pure f
          let q ← underRun src dir j.flags j.rootArgs j.args s!"hunder{hunder.size}" fl o.fails o.«of» ((j.vexits.find? (·.1 == fl)).map (·.2)) own
          hunder := hunder.push (fl, o.fails, o.«of», tw, own, q)
          pure q
      let key := s!"{s} {fl} {tw}"
      let ls ← if s == "hout" then pure (textLines q.stdout)
        else if s == "herr" then pure (q.lines.toList.flatMap (·.splitOn "\n"))
        else
          match (← get).bin.map (·.1), profs.find? (·.1 == key) with
          | _, some (_, l) => pure l
          | none, none => throw s!"{n}: {s} needs the run clause"
          | some plain, none =>
            let l ← if j.emit then profEmit f dir s!"{s}{profs.size}" (uargsOf j.flags j.rootArgs j.args fl) (s == "trace") else profLines f dir s!"{s}{profs.size}" (uargsOf j.flags j.rootArgs j.args fl) (← get).objs (s == "trace") plain (j.xs.back?.getD {})
            profs := profs.push (key, l)
            pure l
      if j.emit then continue
      let ls := selectLines (filterOpts ls o) la
      if o.json then
        for l in ls do
          if res.any (reFind · l) then
            if let .error e := Json.parse l then throw s!"{n}: {s} line is not JSON ({e}): {l}"
      for k in ← matchCounts dir ls res o do
        unless cmatchOk ng cnt k do throw s!"{n}: {s} has {k} match(es) of {res}, want {cmatchWhat ng cnt}{(u.map (s!" under {·}")).getD ""}"
    part s!"{j.hm.size} hpl output patterns"

def stepScripts : R Unit := do
  let j ← read
  for c in j.shs do discard <| proc s!"sh {c}" "bash" #["-c", c]
  unless j.shs.isEmpty do part s!"{j.shs.size} scripts"

def jobBody : R String := do
  let j ← read
  if let some s ← stepLean then return s
  if let some s ← stepRefusalChecks then return s
  let hp ← if j.onlyOracle then pure none else some <$> stepHpl
  if let some p := hp then
    if j.refuses then stepRefused p else stepAccepted p
  stepExplain
  stepOracles
  stepObjs
  stepAllocs
  stepRun
  stepTwin
  stepSites
  stepSchema
  stepHplOutput hp
  unless j.emit do
    runCmds true
    stepScripts
  return ", ".intercalate (← get).parts.toList

def runFile (name : String) (f : FilePath) : IO UInt32 := do
  let dir0 := outDir / name
  if ← dir0.pathExists then IO.FS.removeDirAll dir0
  IO.FS.createDirAll dir0
  let dir ← IO.FS.realPath dir0
  stage dir f
  let input ← IO.FS.readFile f
  let libs ← match ← (buildOleans dir input).run with
    | .ok l => pure l
    | .error e => IO.println s!"FAIL: {name}: {e}"; return 1
  Lean.initSearchPath (← Lean.findSysroot)
  if !libs.isEmpty then Lean.searchPathRef.modify ((← IO.FS.realPath dir) :: ·)
  Hpl.Io.enableInitializers
  let some env ← Elab.runFrontend input {} f.toString (Name.mkSimple "HplTestFile")
    | IO.println s!"FAIL: {name}: does not elaborate"; return 1
  let ds := (env.constants.map₂.toList.filterMap fun (n, _) => if ((privateToUserName? n).getD n).isInternal then none else (expectParam.getParam? env n).map (n, ·)).toArray.qsort (·.1.toString < ·.1.toString)
  let cls := ds.toList.flatMap (·.2)
  unless cls.any testClause do return 2
  let f := match cls.findSome? (fun | .src p => some p | _ => none) with | some p => FilePath.mk p | none => f
  let job : Job := { name, f, dir, input, env, libs, ds, cls, emit := ← emitOnly }
  let r : Except String String ← ExceptT.run ((jobBody.run job).run' { vbuilds := #[("hpl", job.c)] })
  match r with
  | .ok s => IO.println s!"ok: {name}: {s}"; return 0
  | .error e => IO.println s!"FAIL: {name}: {e}"; return 1


def marked (txt : String) : Bool :=
  (txt.splitOn "\n").any fun l => has l "@[" && has l "expect "

def sourceFiles : IO (Array (FilePath × Bool)) := do
  let mut out := #[]
  for f in ← System.FilePath.walkDir "tests" do
    if Harness.Coverage.isTestSource f then out := out.push (f, marked (← IO.FS.readFile f))
  return out

def testFiles : IO (Array (String × FilePath)) := do
  let mut out := #[]
  for (f, m) in ← sourceFiles do
    if m then
      let n := dropS 6 f.toString
      out := out.push (String.ofList (n.toList.take (n.length - 5)), f)
  return out.qsort (·.1 < ·.1)

def unrunEntries : IO (Except String (List Harness.Coverage.Entry)) :=
  return Harness.Coverage.parse (← IO.FS.readFile Harness.Coverage.unrunFile)

def coverage (es : List Harness.Coverage.Entry) : IO (List String) := do
  let fs ← sourceFiles
  let ms := (fs.filter (·.2)).toList.map (·.1.toString)
  return Harness.Coverage.problems (fs.toList.map (·.1.toString)) ms.contains es

def nameMatches (p n : String) : Bool := glob p n || n.startsWith (p ++ "/")

def selected (pats skips : List String) (n : String) : Bool :=
  (pats.isEmpty || pats.any (nameMatches · n)) && !skips.any (nameMatches · n)

structure Opts where
  jobs : Option Nat := none
  list : Bool := false
  emit : Bool := false
  pats : List String := []
  skips : List String := []
  vals : List (String × String) := []

def Opts.get (o : Opts) (k dflt : String) : String := (o.vals.reverse.lookup k).getD dflt

def valued : List String := ["step-timeout", "run-timeout", "file-timeout", "memory", "oracle-cache", "with", "hpl-jobs", "hpl-jobs-out"]

def parseOpts : List String → Opts → Except String Opts
  | "-j" :: n :: r, o => match n.toNat? with
    | some k => parseOpts r { o with jobs := some k }
    | none => .error s!"-j {n}: not a number"
  | "--list" :: r, o => parseOpts r { o with list := true }
  | "--emit" :: r, o => parseOpts r { o with emit := true }
  | "--skip" :: p :: r, o => parseOpts r { o with skips := o.skips ++ [p] }
  | ["--skip"], _ => .error "--skip needs a test name pattern"
  | a :: r, o =>
    if a.startsWith "--" then
      if valued.contains (dropS 2 a) then
        match r with
        | v :: r =>
          if (dropS 2 a).endsWith "-timeout" && v.toNat?.isNone then .error s!"{a} {v}: not a number of seconds"
          else parseOpts r { o with vals := o.vals ++ [(dropS 2 a, v)] }
        | [] => .error s!"{a} needs a value"
      else .error s!"unknown option {a}; options: -j N, --list, --emit, --skip PAT, {" ".intercalate (valued.map (s!"--{·} V"))}, test name patterns"
    else parseOpts r { o with pats := o.pats ++ [a] }
  | [], o => .ok o

def lastWith (ls : List String) (pre : String) : Option String :=
  (ls.reverse.find? (·.startsWith pre)).map (dropS pre.length)

def scopeWorks : IO Bool := do
  let r ← (IO.Process.output { cmd := "systemd-run", args := #["--user", "--scope", "-q", "true"], stdin := .null }).toBaseIO
  return r.toOption.any (·.exitCode == 0)

def oomKills : IO Nat := do
  try
    let some p := (lns (← IO.FS.readFile "/proc/self/cgroup")).findSome? fun l => if l.startsWith "0::" then some (dropS 3 l) else none | return 0
    let ev ← IO.FS.readFile s!"/sys/fs/cgroup{p}/memory.events"
    return ((lns ev).findSome? fun l => if l.startsWith "oom_kill " then (dropS 9 l).trimAscii.toString.toNat? else none).getD 0
  catch _ => return 0

def cacheDir (o : Opts) : IO (Option String) := do
  match o.get "oracle-cache" "" with
  | "off" => return none
  | "" =>
    let r ← IO.Process.output { cmd := "sh", args := #["-c", "cat flake.lock lean-toolchain | sha256sum"], stdin := .null }
    let home := (← IO.getEnv "HOME").getD "."
    return some s!"{home}/.cache/hpl-check/oracle-{String.ofList (r.stdout.toList.take 12)}"
  | d => return some d

def writeOptions (o : Opts) : IO (Option String) := do
  IO.FS.createDirAll outDir
  let log := (← IO.FS.realPath outDir) / "check.log"
  IO.FS.writeFile log ""
  let cache ← if o.emit then pure none else cacheDir o
  let commit ← if cache.isSome then do
      let r ← (IO.Process.output { cmd := "git", args := #["rev-parse", "--short=10", "HEAD"], stdin := .null }).toBaseIO
      pure (some (match r with
        | .ok r => if r.exitCode == 0 then r.stdout.trimAscii.toString else "-"
        | .error _ => "-"))
    else pure none
  let hpl := some (← IO.FS.realPath (o.get "with" ".lake/build/bin/leaner")).toString
  let kv : List (String × Option String) := [("jobs", o.jobs.map fun n => toString (n.max 1)), ("step-timeout", some (o.get "step-timeout" "900")), ("run-timeout", some (o.get "run-timeout" "120")),
    ("file-timeout", some (o.get "file-timeout" "1800")), ("memory", some (o.get "memory" "12G")), ("with", hpl), ("check-log", some log.toString), ("emit", if o.emit then some "1" else none),
    ("oracle-cache", cache), ("check-commit", commit)]
  IO.FS.writeFile optionsFile (String.join (kv.filterMap fun (k, v) => v.map (s!"{k}={·}\n")))
  return cache

def suiteEnd (cache : Option String) (rc : UInt32) : IO UInt32 := do
  let log ← IO.FS.readFile (outDir / "check.log")
  unless log.isEmpty do
    IO.print log
    IO.println s!"check-summary skip={((lns log).filter (·.startsWith "check-skip")).length} run={((lns log).filter (·.startsWith "check-run")).length}"
  if let some d := cache then
    try IO.println (← Harness.OracleCacheGc.gc d 3600 7) catch e => IO.println s!"oracle-cache-gc: {e}"
  let mem := (← IO.getEnv "HPL_MEMCAP").getD "off"
  if mem != "off" && (← IO.getEnv "HPL_TEST_CAP").isNone then
    let n ← oomKills
    if n > 0 then
      IO.println s!"FAIL: memcap: {n} process(es) of lake test killed at the memory limit {mem} (lake test -- --memory SIZE changes it); the \"exit 137\" or FAIL line above names the test: rerun it alone"
      return if rc == 0 then 1 else rc
  return rc

inductive Item where
  | test (name : String) (file : FilePath)
  | hpl (job : String)

def hplJob (exe : String) (out : FilePath) (job : String) (env : Array (String × Option String)) : IO Unit := do
  let kind :: name :: src :: rest := job.splitOn "|" | throw (IO.userError s!"hpl job `{job}`: want kind|name|source|args")
  let args := (("|".intercalate rest).splitOn " ").filter (!·.isEmpty)
  let dir := out / kind
  IO.FS.createDirAll (dir / ".log")
  let c := dir / s!"{name}.c"
  let r ← IO.Process.output { cmd := "timeout", args := #["600", exe, src, "-o", c.toString] ++ args.toArray, env, stdin := .null }
  IO.FS.writeFile (dir / ".log" / s!"{name}.log") (r.stdout ++ r.stderr)
  if r.exitCode != 0 then
    for f in ← dir.readDir do
      if f.fileName == s!"{name}.c" || (f.fileName.startsWith s!"{name}.part" && f.fileName.endsWith ".c") then IO.FS.removeFile f.path
    IO.FS.writeFile (dir / ".log" / s!"{name}.fail") s!"{kind}/{name} rc={r.exitCode}\n"

def suite (o : Opts) : IO UInt32 := do
  let app ← IO.appPath
  let all ← testFiles
  let sel := all.filter (selected o.pats o.skips ·.1)
  if o.list then
    for (n, _) in sel do IO.println n
    return 0
  let es ← match ← unrunEntries with
    | .ok es => pure es
    | .error e => IO.println s!"lake-test: FAIL {e}"; return 2
  let cov ← coverage es
  for p in cov do IO.println s!"coverage: FAIL {p}"
  let sel := if o.emit then sel.filter (·.1.endsWith "Drive") ++ sel.filter (!·.1.endsWith "Drive") else sel
  if sel.isEmpty then
    IO.println s!"lake-test: FAIL no test matches {o.pats} (lake test -- --list names them)"; return 2
  let cores := ((← IO.Process.output { cmd := "nproc" }).stdout.trimAscii.toString.toNat?).getD 4
  let j := (o.jobs.getD cores).max 1
  for (name, flags) in [("live", #[]), ("live-hpl", #["-DHPL_RUNTIME_HPL"])] do
    let obj := outDir / s!"{name}.o"
    match ← (proc obj.toString "leanc" (flags ++ #["-c", "tests/Harness/live.c", "-o", obj.toString])).run with
    | .error e => IO.println s!"lake-test: FAIL {e}"; return 1
    | .ok _ => discard <| Harness.Drive.arch outDir s!"{name}.a" #[obj]
  match ← (proc "lake build leaner" "lake" #["-q", "build", "leaner"]).run with
  | .error e => IO.println s!"lake-test: FAIL {e}"; return 1
  | .ok _ => pure ()
  let t0 ← IO.monoMsNow
  let hplJobs ← match o.get "hpl-jobs" "" with
    | "" => pure []
    | f => pure ((lns (← IO.FS.readFile f)).filter (!·.isEmpty))
  let jobsOut : FilePath := o.get "hpl-jobs-out" "."
  let hplExe := o.get "with" ".lake/build/bin/leaner"
  let queue ← IO.mkRef (sel.toList.map (fun (n, f) => Item.test n f) ++ hplJobs.map Item.hpl)
  let fails ← IO.mkRef (#[] : Array String)
  let ran ← IO.mkRef 0
  let env ← childEnv
  let lim := toString (← fileLimit)
  let cap := ((← IO.getEnv "HPL_TEST_CAP").filter (· != "")).map fun m =>
    #["systemd-run", "--user", "--scope", "-q", "-p", s!"MemoryMax={m}", "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--", "sh", "-c",
      "timeout \"$@\"; rc=$?; n=$(awk '/^oom_kill /{print $2}' \"/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.events\"); " ++
      "[ \"${n:-0}\" = 0 ] || { echo \"FAIL: $HPL_TEST_NAME: memcap: $n process(es) killed at the memory limit " ++ m ++ " (lake test -- --memory SIZE changes it)\"; [ $rc = 0 ] && rc=1; }; exit $rc", "memcap"]
  let worker : IO Unit := do
    repeat
      let some item ← queue.modifyGet (fun | [] => (none, []) | x :: xs => (some x, xs)) | break
      let (n, f) ← match item with
        | .hpl job => do hplJob hplExe jobsOut job env; continue
        | .test n f => pure (n, f)
      let s0 ← IO.monoMsNow
      let targv := #[lim, app.toString, "--file", n, f.toString]
      let r ← match cap with
        | some c => IO.Process.output { cmd := c[0]!, args := c.extract 1 c.size ++ targv, env := env.push ("HPL_TEST_NAME", some n), stdin := .null }
        | none => IO.Process.output { cmd := "timeout", args := targv, env, stdin := .null }
      let secs := ((← IO.monoMsNow) - s0) / 1000
      let ls := (r.stdout.splitOn "\n").filter (!·.isEmpty)
      let listed := Harness.Coverage.entryOf es f.toString
      let unrun := r.exitCode == 2 && listed.isSome
      unless unrun do ran.modify (· + 1)
      let misListed := r.exitCode != 2 && listed.any (·.exact)
      let block := if unrun then
          s!"test={n} result=unrun secs={secs} why=\"{(listed.map (·.why)).getD ""}\"\n"
        else if misListed then
          s!"test={n} result=FAIL secs={secs} why=\"has clauses to run, yet {Harness.Coverage.unrunFile} lists it\"\n"
        else if r.exitCode == 0 then
          s!"test={n} result=ok secs={secs} summary=\"{(lastWith ls s!"ok: {n}: ").getD ""}\"\n"
        else
          let why := (lastWith ls s!"FAIL: {n}: ").getD (if r.exitCode == 124 then s!"timed out after {lim}s" else if r.exitCode == 2 then "marked @[expect] but no clause to run" else s!"exit {r.exitCode}")
          let rest := ((r.stdout ++ r.stderr).splitOn "\n").filter (!·.isEmpty) |>.map ("  " ++ ·)
          s!"test={n} result=FAIL secs={secs} why=\"{(why.splitOn "\n").head!}\"\n" ++ "\n".intercalate rest ++ "\n"
      if misListed || (r.exitCode != 0 && !unrun) then fails.modify (·.push n)
      let h ← IO.getStdout
      h.putStr block
      h.flush
  let ts ← (List.range (j.min sel.size)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  for t in ts do
    if let .error e ← IO.wait t then IO.println s!"lake-test: FAIL internal: {e}"; return 1
  let fs ← fails.get
  let secs := ((← IO.monoMsNow) - t0) / 1000
  if fs.isEmpty && cov.isEmpty then
    IO.println s!"lake-test: ok tests={← ran.get} secs={secs} jobs={j}"; return 0
  IO.println s!"lake-test: FAIL tests={← ran.get} failed={fs.size} coverage={cov.length} names={",".intercalate fs.toList} secs={secs} jobs={j}; rerun one: lake test -- NAME"
  return 1

def parent (args : List String) : IO UInt32 := do
  unless ← ("tools" / "cc" / "leanc" : FilePath).pathExists do
    IO.println "lake-test: FAIL run from the repository root (no tools/cc/leanc here)"; return 2
  let o ← match parseOpts args {} with
    | .ok o => pure o
    | .error e => IO.println s!"lake-test: FAIL {e}"; return 2
  let app ← IO.appPath
  let mut env : Array (String × Option String) := #[]
  if (← IO.getEnv "HPL_TEST_GEN").isNone then
    let q ← IO.Process.output { cmd := "lake", args := #["query", "leanercc"], stdin := .null }
    unless q.exitCode == 0 do
      IO.println s!"lake-test: FAIL lake query leanercc exits {q.exitCode}\n{q.stderr}"; return 2
    let g := q.stdout.trimAscii.toString
    let path := (← IO.getEnv "PATH").getD ""
    env := #[("PATH", some s!"{g}/bin:{path}"), ("HPL_TEST_GEN", some g)]
  let mem := o.get "memory" "12G"
  if (← IO.getEnv "HPL_MEMCAP").isNone then
    env := env.push ("HPL_MEMCAP", some mem)
    if mem != "off" then
      if ← scopeWorks then
        env := env.push ("HPL_TEST_CAP", some mem)
      else
        IO.println "memcap: no working 'systemd-run --user --scope' here: lake test runs WITHOUT a memory limit; watch its memory or run it on a machine with systemd"
        env := env.set! (env.size - 1) ("HPL_MEMCAP", some "off")
  unless env.isEmpty do
    let ch ← IO.Process.spawn { cmd := app.toString, args := args.toArray, env }
    return ← ch.wait
  let cache ← writeOptions o
  suiteEnd cache (← suite o)

end Harness.Test
