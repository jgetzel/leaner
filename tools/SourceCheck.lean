import SourceCheck.Lock
import SourceCheck.Escapes
import SourceCheck.Libs
import SourceCheck.Reentry
import SourceCheck.Views
import SourceCheck.Produced
import SourceCheck.Warnings
import SourceCheck.EnvLint
import SourceCheck.Layers

open Lean System SourceCheck

def subs : List (String × (World → Opts → IO Report)) :=
  [("escapes", Escapes.report), ("partials", Escapes.partialsReport), ("lock", Lock.report), ("libs", Libs.report), ("reentry", Reentry.report), ("views", Views.report), ("produced", Produced.report), ("warnings", Warnings.report), ("envlint", EnvLint.report), ("layers", Layers.report)]

def compare (o : Opts) (f : String) (lines : Array String) : IO (Array String) := do
  let old := (← readRaw f).toArray
  let old := if old.back? == some "" then old.pop else old
  let old := if o.scoped then old.filter fun l => o.only.contains (l.splitOn "\t").head!.toName else old
  if old == lines then return #[]
  let oldSet : Std.HashSet String := old.foldl (·.insert ·) {}
  let newSet : Std.HashSet String := lines.foldl (·.insert ·) {}
  let gone := (old.filter (!newSet.contains ·)).map ("- " ++ ·)
  let added := (lines.filter (!oldSet.contains ·)).map ("+ " ++ ·)
  let order := if gone.isEmpty && added.isEmpty then #["the same lines in another order"] else #[]
  return gone ++ added ++ order ++
    #[s!"{f} is stale ({gone.size} lines gone, {added.size} new): source-check {o.sub} --write {f}" ++ (if o.scoped then " without --only" else "")]

def emit (o : Opts) (r : Report) : IO Bool := do
  let mut errs := r.errors
  if let some f := o.get? "--write" then
    if let some d := (FilePath.mk f).parent then
      if !d.toString.isEmpty then IO.FS.createDirAll d
    IO.FS.writeFile f (String.join (r.lines.toList.map (· ++ "\n")))
  else if let some f := o.get? "--check" then
    errs := errs ++ (← compare o f r.lines)
  else
    for l in r.lines do IO.println l
  for e in errs do IO.println s!"{o.sub}: FAIL: {e}"
  if errs.isEmpty then IO.println s!"{o.sub}: ok: {r.ok}"
  return errs.isEmpty

def split (args : List String) : Array Opts := Id.run do
  let mut out := #[]
  let mut cur : Array String := #[]
  for a in args ++ ["+"] do
    if a == "+" then
      if let some s := cur[0]? then out := out.push { sub := s, args := cur.extract 1 cur.size }
      cur := #[]
    else cur := cur.push a
  return out

def childGroups (rs : Array Name) : IO (Array (Array Name)) := do
  if rs.size ≤ 1 then return rs.map (#[·])
  let r ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--groups"] ++ rs.map toString, stdin := .null }
  unless r.exitCode == 0 do throw (IO.userError s!"source-check --groups exits {r.exitCode}: {r.stderr}")
  return ((r.stdout.splitOn "\n").filter (· != "")).toArray.map fun l => ((l.splitOn " ").filter (· != "")).toArray.map String.toName

unsafe def main (args : List String) : IO UInt32 := do
  if args.head? == some "--groups" then
    initSearchPath (← findSysroot)
    for g in ← groupsOf (args.tail.toArray.map String.toName) do IO.println (" ".intercalate (g.map toString).toList)
    return 0
  let cmds := split args
  if cmds.isEmpty then
    IO.eprintln s!"usage: source-check SUB [--root M]... [--scan P]... [--write F | --check F] [+ SUB ...]...; SUB is one of {", ".intercalate (subs.map (·.1))}"
    return 2
  for o in cmds do
    if !(subs.any (·.1 == o.sub)) then
      IO.eprintln s!"source-check: unknown {o.sub}; one of {", ".intercalate (subs.map (·.1))}"
      return 2
  initSearchPath (← findSysroot)
  let w : World := { cache := ← IO.mkRef #[], enable := Lean.enableInitializersExecution, groups := childGroups }
  let mut ok := true
  for o in cmds do
    let some (_, f) := subs.find? (·.1 == o.sub) | continue
    try
      ok := (← emit o (← f w o)) && ok
    catch e =>
      IO.println s!"{o.sub}: FAIL: {e}"
      ok := false
  return if ok then 0 else 1
