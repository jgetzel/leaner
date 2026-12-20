import SourceCheck.Env

open System

namespace SourceCheck.Layers

def lns (s : String) : List String := s.splitOn "\n"

def tabs (l : String) : List String := l.splitOn "\t"

structure Known where
  file : String
  imp : String
  reason : String

def importedModules (src : String) : List String := Id.run do
  let mut out := []
  for l in lns src do
    let ws := (l.splitOn " ").filter (· != "")
    if ws.isEmpty || ws == ["module"] then continue
    let ws := ws.dropWhile (fun w => w == "public" || w == "private" || w == "meta")
    match ws with
    | "import" :: "all" :: ms | "import" :: ms => out := out ++ ms
    | _ => break
  return out

def layerOfModule (order : Array String) (m : String) : Option String :=
  match m.splitOn "." with
  | "Hpl" :: l :: _ => some l
  | l :: _ => if order.contains l then some l else none
  | _ => none

partial def walk (root rel : String) : IO (Array String) := do
  let dir : FilePath := if rel.isEmpty then root else FilePath.mk root / rel
  let mut out := #[]
  for e in ← dir.readDir do
    let r := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
    if ← e.path.isDir then out := out ++ (← walk root r)
    else if e.fileName.endsWith ".lean" then out := out.push r
  return out

structure Only where
  mod : String
  file : String
  reason : String

def parseOnly (s : String) : Except String (Array Only) := do
  let mut out := #[]
  for l in (lns s).filter (· != "") do
    match tabs l with
    | [m, f, r] =>
      if r.trimAscii.isEmpty then throw s!"only-importer edge {m} {f} has no reason"
      out := out.push { mod := m, file := f, reason := r }
    | _ => throw s!"only-importer line needs module, importing file, reason separated by tabs: {l}"
  return out

def sourceFiles (root : String) (dirs : List String) : IO (Array String) := do
  let mut out := #[]
  for e in ← (FilePath.mk root).readDir do
    if e.fileName.endsWith ".lean" && !(← e.path.isDir) then out := out.push e.fileName
  for d in dirs do
    if ← (FilePath.mk root / d).isDir then out := out ++ (← walk root d)
  return out

def checkOnly (root : String) (dirs : List String) (only : Array Only) (scope : Option (Array String) := none) : IO (Array String) := do
  let mut fails := #[]
  let mut seen : Array (String × String) := #[]
  for f in ← sourceFiles root dirs do
    if !(scope.all (·.contains f)) then continue
    for m in importedModules (← IO.FS.readFile (FilePath.mk root / f)) do
      let allowed := only.filter (·.mod == m)
      if allowed.isEmpty then continue
      if allowed.any (·.file == f) then seen := seen.push (m, f)
      else fails := fails.push s!"{f}: imports {m}, which only {", ".intercalate (allowed.map (·.file)).toList} may import"
  for o in only do
    unless seen.contains (o.mod, o.file) || !(scope.all (·.contains o.file)) do fails := fails.push s!"stale only-importer edge: {o.mod} {o.file}"
  return fails

def parseKnown (s : String) : Except String (Array Known) := do
  let mut out := #[]
  for l in (lns s).filter (· != "") do
    match tabs l with
    | [f, i, r] =>
      if r.trimAscii.isEmpty then throw s!"known edge {f} {i} has no reason"
      out := out.push { file := f, imp := i, reason := r }
    | _ => throw s!"known edge line needs file, import, reason separated by tabs: {l}"
  return out

structure Roots where
  layer : String
  allowed : List String

def parseRoots (s : String) : Except String (Array Roots) := do
  let mut out := #[]
  for l in (lns s).filter (· != "") do
    match tabs l with
    | [ly, a] =>
      let allowed := (a.splitOn " ").filter (· != "")
      if allowed.isEmpty then throw s!"import-roots line for {ly} lists no roots"
      out := out.push { layer := ly, allowed }
    | _ => throw s!"import-roots line needs layer, allowed roots separated by a tab: {l}"
  return out

def layerFiles (root : String) (dirs : List String) : IO (Array (String × String)) := do
  let mut out := #[]
  for d in dirs do
    unless ← (FilePath.mk root / d).isDir do continue
    for f in ← walk root d do
      let parts := f.splitOn "/"
      let some top := parts[1]? | continue
      out := out.push (f, if parts.length == 2 then (top.dropEnd ".lean".length).toString else top)
  return out

def libDirs : List String := ["Hpl", "gear"]

def checkRoots (root : String) (roots : Array Roots) (dirs : List String := libDirs) (scope : Option (Array String) := none) : IO (Array String) := do
  let mut fails := #[]
  for (f, layer) in ← layerFiles root dirs do
    if !(scope.all (·.contains f)) then continue
    let some r := roots.find? (·.layer == layer) | continue
    for m in importedModules (← IO.FS.readFile (FilePath.mk root / f)) do
      let top := (m.splitOn ".").headD m
      unless r.allowed.contains top do fails := fails.push s!"{f}: imports {m}, outside the roots {" ".intercalate r.allowed} of layer {layer}"
  return fails

def check (root : String) (order : Array String) (known : Array Known) (dirs : List String := libDirs) (scope : Option (Array String) := none) : IO (Array String) := do
  let rank (l : String) : Option Nat := order.findIdx? (· == l)
  let mut fails := #[]
  let mut seen : Array (String × String) := #[]
  for (f, layer) in ← layerFiles root dirs do
    if !(scope.all (·.contains f)) then continue
    let some lr := rank layer
      | fails := fails.push s!"{f}: layer {layer} is not in the layer table"; continue
    for m in importedModules (← IO.FS.readFile (FilePath.mk root / f)) do
      let some tl := layerOfModule order m | continue
      let some tr := rank tl
        | fails := fails.push s!"{f}: imports {m}, whose layer {tl} is not in the layer table"; continue
      if lr < tr then
        if known.any (fun k => k.file == f && k.imp == m) then seen := seen.push (f, m)
        else fails := fails.push s!"{f}: upward import {m} ({layer} -> {tl})"
  for k in known do
    unless seen.contains (k.file, k.imp) || !(scope.all (·.contains k.file)) do fails := fails.push s!"stale known edge: {k.file} {k.imp}"
  return fails

def load (dir : String) : IO (Array String × Array Known × Array Only × Array Roots) := do
  let rd (f : String) : IO String := IO.FS.readFile (dir ++ "/" ++ f)
  let order := ((lns (← rd "layers.order")).filter (· != "")).toArray
  let known ← IO.ofExcept (parseKnown (← rd "layers.known"))
  let only ← IO.ofExcept (parseOnly (← rd "layers.only"))
  let roots ← IO.ofExcept (parseRoots (← rd "layers.roots"))
  return (order, known, only, roots)

def report (_ : World) (o : Opts) : IO Report := do
  let tree := o.getD "--tree" "."
  let (order, known, only, roots) ← load (o.getD "--tables" "tests/source-check")
  let dirs := if (o.all "--dir").isEmpty then libDirs else (o.all "--dir").toList
  let onlyDirs := if (o.all "--only-dir").isEmpty then ["Hpl", "gear", "tests"] else (o.all "--only-dir").toList
  let checks := ((o.getD "--checks" "order,roots,only").splitOn ",")
  let scope := if o.scoped then some (o.only.map fileOf) else none
  let mut errors := #[]
  if checks.contains "order" then errors := errors ++ (← check tree order known dirs scope)
  if checks.contains "roots" then errors := errors ++ (← checkRoots tree roots dirs scope)
  if checks.contains "only" then errors := errors ++ (← checkOnly tree onlyDirs only scope)
  return { errors, ok := s!"{order.size} layers, {known.size} known upward edges, {only.size} only-importer edges, {roots.size} rooted layers" }

end SourceCheck.Layers
