import SourceCheck.Env
import Batteries.Tactic.Lint

open Lean Meta Batteries.Tactic.Lint

namespace SourceCheck.EnvLint

def named (n : Name) (l : Batteries.Tactic.Lint.Linter) : NamedLinter := { l with name := n, declName := `Batteries.Tactic.Lint ++ n }

def available : Array NamedLinter :=
  #[named `unusedArguments unusedArguments, named `checkType checkType, named `synTaut synTaut, named `unusedHavesSuffices unusedHavesSuffices,
    named `impossibleInstance impossibleInstance, named `nonClassInstance nonClassInstance, named `simpNF simpNF, named `simpComm simpComm]

def pick (o : Opts) : Except String (Array NamedLinter) :=
  match o.get? "--linters" with
  | none => .ok available
  | some "all" => .ok available
  | some s =>
    let want := (s.splitOn ",").map String.toName
    match want.find? fun w => !available.any (·.name == w) with
    | some w => .error s!"unknown linter {w}; one of {", ".intercalate (available.map (toString ·.name)).toList}"
    | none => .ok (available.filter fun l => want.contains l.name)

structure Hit where
  line : Nat
  file : String
  decl : String
  linter : String
  text : String

def one (env : Environment) (m : Name) (ls : Array NamedLinter) : IO (Array Hit) :=
  core env do
    let results ← lintCore (constsOf env m) ls
    let mut out := #[]
    for (l, rs) in results do
      for (d, msg) in rs.toArray do
        let o ← owner d
        let text ← (← addMessageContextPartial msg).toString
        out := out.push { line := ← lineOf o, file := fileOf m, decl := (privateToUserName o).toString, linter := l.name.toString, text := text.replace "\n" " " }
    return out

def want (m : Name) : Bool := inDirs m

def report (w : World) (o : Opts) : IO Report := do
  let ls ← match pick o with
    | .ok ls => pure ls
    | .error e => throw (IO.userError e)
  let knownPath := o.getD "--known" "tests/source-check/envlint-known.txt"
  let envs ← w.roots o layout.treeRoots
  let (mods, missing) ← selected o envs want
  let mut errors := missing
  let mut known : Std.HashMap (String × String) Nat := {}
  let mut order : Array (String × String) := #[]
  let mut n := 0
  for l in ← readRaw knownPath do
    n := n + 1
    if l.trimAscii.isEmpty then continue
    match (l.splitOn " ").filter (· != "") with
    | [d, k] =>
      known := known.insert (d, k) n
      order := order.push (d, k)
    | _ => errors := errors.push s!"{knownPath}:{n}: want <declaration> <linter>, got {l}"
  let ran : List String := (ls.map (toString ·.name)).toList
  let mut seen : Std.HashSet (String × String) := {}
  let mut present : Std.HashSet String := {}
  let mut fresh := 0
  for (m, env) in mods do
    for c in constsOf env m do present := present.insert (privateToUserName c).toString
    for h in (← one env m ls).qsort (·.line < ·.line) do
      seen := seen.insert (h.decl, h.linter)
      unless known.contains (h.decl, h.linter) do
        fresh := fresh + 1
        errors := errors.push s!"{h.file}:{h.line}: {h.decl} [{h.linter}] {h.text}"
  for k in order do
    if !seen.contains k && ran.contains k.2 && (!o.scoped || present.contains k.1) then
      errors := errors.push s!"{knownPath}:{known.getD k 0}: {k.1} [{k.2}] has no finding left: delete the line (the list only shrinks)"
  return { errors, ok := s!"{mods.size} modules, {", ".intercalate ran}; {seen.size} findings, all known" }

end SourceCheck.EnvLint
