import SourceCheck.Env

open Lean System

namespace SourceCheck.Warnings

structure Msg where
  mod : Name
  level : String
  file : String
  line : Nat
  col : Nat
  text : String

def namePart (s : String) : String := String.ofList (s.toList.takeWhile fun c => c.isAlphanum || c == '.' || c == '_')

def linterOf (t : String) : String :=
  match (t.splitOn "set_option linter.").drop 1 with
  | r :: _ => "linter." ++ namePart r
  | [] =>
    if (t.splitOn "has been deprecated").length > 1 then "deprecated"
    else if (t.splitOn "declaration uses `sorry`").length > 1 then "sorry"
    else if (t.splitOn "unused").length > 1 then "unused-other"
    else "other: " ++ String.intercalate " " (((t.splitOn "\n").head!.splitOn " ").drop 1 |>.take 4)

def position (t : String) : String × Nat × Nat :=
  match t.splitOn ":" with
  | f :: l :: c :: _ => (f, l.toNat?.getD 0, (c.takeWhile Char.isDigit).toNat?.getD 0)
  | _ => ("", 0, 0)

def head (m : Msg) : String := s!"{m.file}:{m.line}:{m.col}: {m.level}"

def render (m : Msg) : String := s!"{head m}: {(m.text.splitOn "\n\n").head!.replace "\n" " "} [{linterOf m.text}]"

def traceOf (dir : FilePath) (m : Name) : FilePath :=
  (m.components.foldl (fun p c => p / c.toString) dir).addExtension "trace"

def readTrace (dir : FilePath) (m : Name) : IO (Option (Array Msg)) := do
  let f := traceOf dir m
  unless ← f.pathExists do return none
  let j ← match Json.parse (← IO.FS.readFile f) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{f}: {e}")
  let log := ((j.getObjValAs? (Array Json) "log").toOption).getD #[]
  unless log.any (fun e => ((e.getObjValAs? String "level").toOption) == some "trace") do return none
  let mut out := #[]
  for e in log do
    let level := ((e.getObjValAs? String "level").toOption).getD ""
    let text := ((e.getObjValAs? String "message").toOption).getD ""
    if level == "warning" || level == "error" then
      let (file, line, col) := position text
      let body := (text.drop (file.length + (toString line).length + (toString col).length + 3)).toString.trimAscii.toString
      out := out.push { mod := m, level, file, line, col, text := body }
  return some out

def allMods (dir : FilePath) : IO (Array Name) := do
  let mut out := #[]
  for p in ← dir.walkDir do
    if p.extension == some "trace" then
      let rel := String.ofList (p.toString.toList.drop (dir.toString.length + 1))
      out := out.push (modOfPath (FilePath.mk rel))
  return out.qsort (·.toString < ·.toString)

def tally (xs : Array String) : Array (String × Nat) :=
  let m : Std.HashMap String Nat := xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}
  m.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

structure Hunks where
  file : String
  lo : Nat
  hi : Nat

def numAfter (s : String) : Nat := (namePart' s).toNat?.getD 0
where namePart' (s : String) : String := String.ofList (s.toList.takeWhile Char.isDigit)

def changedHunks (base : String) : IO (Array Hunks × Array String) := do
  let d ← IO.Process.output { cmd := "git", args := #["diff", "-U0", "--no-color", base, "--", "*.lean"], stdin := .null }
  let u ← IO.Process.output { cmd := "git", args := #["ls-files", "--others", "--exclude-standard", "--", "*.lean"], stdin := .null }
  let mut file := ""
  let mut out := #[]
  for l in d.stdout.splitOn "\n" do
    if l.startsWith "+++ b/" then file := (l.drop 6).toString
    else if l.startsWith "@@" then
      match l.splitOn " " with
      | _ :: _ :: p :: _ =>
        let p := (p.drop 1).toString
        let (a, n) := match p.splitOn "," with
          | [a, n] => (numAfter a, numAfter n)
          | a :: _ => (numAfter a, 1)
          | [] => (0, 1)
        if n > 0 then out := out.push { file, lo := a, hi := a + n - 1 }
      | _ => pure ()
  return (out, ((u.stdout.splitOn "\n").filter (· != "")).toArray)

def report (_ : World) (o : Opts) : IO Report := do
  let dir : FilePath := o.getD "--lib" ".lake/build/lib/lean"
  if o.has "--count" then
    let mods ← if o.scoped then pure o.only else allMods dir
    let mut all : Array Msg := #[]
    let mut per : Array (String × Nat) := #[]
    let mut missing := #[]
    for m in mods do
      match ← readTrace dir m with
      | some ms =>
        all := all ++ ms
        if !ms.isEmpty then per := per.push (m.toString, ms.size)
      | none => missing := missing.push s!"{m}: no build log in {dir}: restored from the cache or never built"
    let by_ := tally (all.map fun m => s!"{m.level}\t{linterOf m.text}")
    let perSorted := per.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)
    let lines := by_.map (fun (k, n) => s!"count\t{k}\t{n}") ++ perSorted.map fun (m, n) => s!"module\t{m}\t{n}"
    return { lines, errors := if o.has "--strict" then missing else #[], ok := s!"{all.size} warnings and errors in {mods.size - missing.size} modules, {by_.size} kinds; {missing.size} modules have no build log and are not counted" }
  let mut errors := #[]
  let mut old := 0
  let mut mods := 0
  let (hunks, untracked) ← match o.get? "--changed" with
    | some b => changedHunks b
    | none => pure (#[], #[])
  let changed := o.get? "--changed"
  for m in o.only do
    match ← readTrace dir m with
    | none => errors := errors.push s!"{m}: no build log in {dir} (never built, or restored from the Lake cache without its log): change the file and lake build +{m}"
    | some ms =>
      mods := mods + 1
      for x in ms do
        let isNew := changed.isNone || untracked.contains x.file || hunks.any fun h => h.file == x.file && h.lo ≤ x.line && x.line ≤ h.hi
        if isNew then errors := errors.push (render x) else old := old + 1
  return { lines := if old > 0 then #[s!"warnings: {old} older warnings in the touched modules are not on changed lines"] else #[], errors, ok := s!"{mods} modules, no warnings{if changed.isSome then " on changed lines" else ""}" }

end SourceCheck.Warnings
