import Lean

open Lean Meta System

namespace SourceCheck

structure Layout where
  spec : Name := `Hpl.Spec
  specs : Name := `Hpl.Specs
  gearSpecs : Name := `GearSpecs
  ofPass : Name := `Hpl.Driver.Goals
  passes : Name := `Hpl.Pipeline.passes
  lockDecls : List Name := [passes, `Hpl.Options.TestOpts.onlyRemovesRefusals, `Hpl.AOp.argTys, `Hpl.AOp.resAt,
    `Hpl.PassCache.NameFact, `Hpl.PassCache.instBEqNameFact, `Hpl.PassCache.instHashableNameFact, `Hpl.PassCache.instInhabitedNameFact, `Hpl.PassCache.instReprNameFact, `Hpl.PassCache.instToJsonNameFact]
  runtime : Name := `HplRt
  machine : String := "Machine"
  srcDirs : List (Name × String) := [(`Hpl, "."), (`Leaner, "."), (`HplRt, "runtime"), (`GearSpecs, "gear")]
  libDirs : List (Name × String) := [(`Harness, "tests"), (`LeanerPar, "library"), (`LeanerSimd, "library"), (`Fuzz, "tests/fuzz")]
  compilerPkgs : List Name := [`Init, `Std, `Lean, `Main, `Hpl, `Leaner, `HplRt, `LeanerPar, `LeanerSimd, `Fuzz, `Gear]
  treeRoots : List Name := [`Main, `Harness, `Fuzz, `Hpl, `Leaner.Annot, `HplRt, `LeanerPar, `LeanerSimd, `Harness.Drive, `Harness.Checks,
    `Hpl.Driver.Typed.Finish, `Hpl.Front.PrimRows, `Hpl.Specs, `GearSpecs]
  allow : String := "tests/source-check/escapes.allow"
  partials : String := "tests/source-check/partial-allowed.txt"

def layout : Layout := {}

def last : Name → String
  | .str _ s => s
  | .num _ k => toString k
  | .anonymous => ""

def dirs : List (Name × String) := layout.srcDirs ++ layout.libDirs

def fileOf (m : Name) : String :=
  (((dirs ++ [(`Gear, "gear")]).find? (·.1.isPrefixOf m)).map fun (_, d) => if d == "." then "" else d ++ "/").getD "" ++ (m.toString.replace "." "/") ++ ".lean"

def internal (n : Name) : Bool := n.hasMacroScopes || (privateToUserName n).isInternalDetail

def modOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def dataOf? (env : Environment) (m : Name) : Option ModuleData := do
  let i ← env.getModuleIdx? m
  env.header.moduleData[i.toNat]?

def constsOf (env : Environment) (m : Name) : Array Name :=
  ((dataOf? env m).map (·.constNames)).getD #[]

def importsOf (env : Environment) (m : Name) : Array Name :=
  ((dataOf? env m).map (·.imports.map (·.module))).getD #[]

def core (env : Environment) (x : CoreM α) : IO α :=
  x.toIO' { fileName := "source-check", fileMap := default, maxHeartbeats := 0 } { env }

partial def root (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo c) => c.induct
  | some (.recInfo r) => r.getMajorInduct
  | _ =>
    if let some p := env.getProjectionFnInfo? n then root env p.ctorName
    else if isAuxRecursor env n || isNoConfusion env n then root env n.getPrefix
    else n

def lineOf (n : Name) : CoreM Nat := do
  return ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0

def parentOf (env : Environment) (n : Name) : Name :=
  let p := n.getPrefix
  if env.contains p then p else ((privateToUserName? n).map (·.getPrefix)).getD p

partial def owner (n : Name) : CoreM Name := do
  let env ← getEnv
  let r := root env n
  if r != n then return ← owner r
  let p := parentOf env n
  if p.isAnonymous || !env.contains p || modOf env p != modOf env n then return n
  if internal n then return ← owner p
  match ← findDeclarationRanges? n with
  | none => owner p
  | some rn =>
    match ← findDeclarationRanges? p with
    | some rp =>
      if rp.range.pos.line ≤ rn.range.pos.line && rn.range.endPos.line ≤ rp.range.endPos.line then owner p else return n
    | none => return n

def bodyOf (env : Environment) (ci : ConstantInfo) : Option Expr :=
  match env.find? (Compiler.mkUnsafeRecName ci.name) with
  | some u => u.value? (allowOpaque := true)
  | none => ci.value? (allowOpaque := true)

def modOfPath (p : FilePath) : Name :=
  ((p.withExtension "").toString.splitOn "/").foldl (fun n s => if s.isEmpty || s == "." then n else .str n s) .anonymous

def treeModules : IO (Array Name) := do
  let mut out := #[]
  for (n, d) in dirs do
    let dir : FilePath := (d : FilePath) / (n.toString.replace "." "/")
    if ← (dir.addExtension "lean").pathExists then out := out.push n
    if ← dir.isDir then
      for p in ← dir.walkDir do
        if p.extension == some "lean" then out := out.push (modOfPath (String.ofList (p.toString.toList.drop (d.length + 1))))
  for e in ← ("." : FilePath).readDir do
    if e.fileName.endsWith ".lean" && e.fileName != "lakefile.lean" then
      let m := modOfPath (FilePath.mk e.fileName)
      unless out.contains m do out := out.push m
  return out.filter fun m => !(last m).endsWith "Mutant"

def inDirs (m : Name) : Bool := !m.isAtomic && layout.srcDirs.any (·.1.isPrefixOf m)

structure Opts where
  sub : String
  args : Array String

def Opts.get? (o : Opts) (k : String) : Option String := Id.run do
  for i in [0:o.args.size] do
    if o.args[i]! == k then return o.args[i + 1]?
  return none

def Opts.all (o : Opts) (k : String) : Array String := Id.run do
  let mut out := #[]
  for i in [0:o.args.size] do
    if o.args[i]! == k then
      if let some v := o.args[i + 1]? then out := out.push v
  return out

def Opts.has (o : Opts) (k : String) : Bool := o.args.contains k

def Opts.getD (o : Opts) (k d : String) : String := (o.get? k).getD d

def Opts.only (o : Opts) : Array Name := (o.all "--only").map String.toName

def Opts.scoped (o : Opts) : Bool := !o.only.isEmpty

structure World where
  cache : IO.Ref (Array (Name × Environment))
  enable : BaseIO Unit
  groups : Array Name → IO (Array (Array Name))

def clash (rs : Array Name) : IO (Std.HashMap Name (Array Name) × Array (Name × Name)) := do
  let mut imps : Std.HashMap Name (Array Name) := {}
  let mut defs : Std.HashMap UInt64 (Array Name) := {}
  let mut pairs : Array (Name × Name) := #[]
  let mut todo := rs.toList
  while true do
    let m :: rest := todo | break
    todo := rest
    if imps.contains m then continue
    let (d, _) ← readModuleData (← findOLean m)
    let is := d.imports.map (·.module)
    imps := imps.insert m is
    todo := is.toList ++ todo
    for n in d.constNames do
      let os := defs.getD n.hash #[]
      unless os.contains m do
        pairs := pairs ++ os.map (·, m)
        defs := defs.insert n.hash (os.push m)
  return (imps, pairs)

partial def closure (imps : Std.HashMap Name (Array Name)) (r : Name) (s : NameSet) : NameSet :=
  if s.contains r then s else ((imps.getD r #[]).foldl (fun s i => closure imps i s) (s.insert r))

def groupsOf (rs : Array Name) : IO (Array (Array Name)) := do
  let (imps, pairs) ← clash rs
  let pairs := pairs.toList.eraseDups
  let mut groups : Array (Array Name × NameSet) := #[]
  for r in rs do
    let c := closure imps r {}
    let fits (u : NameSet) : Bool := !pairs.any fun (a, b) =>
      (u.contains a || c.contains a) && (u.contains b || c.contains b) && !(u.contains a && u.contains b) && !(c.contains a && c.contains b)
    match groups.findIdx? (fits ·.2) with
    | some i => groups := groups.modify i fun (g, u) => (g.push r, closure imps r u)
    | none => groups := groups.push (#[r], c)
  return groups.map (·.1)

def World.load (w : World) (rs : Array Name) : IO Environment := do
  w.enable
  let e ← importModules (rs.map ({ module := · })) {} (loadExts := true)
  let has : NameSet := e.header.moduleNames.foldl (·.insert ·) {}
  w.cache.modify fun c => (c.filter fun (_, o) => !o.header.moduleNames.all has.contains).push (rs[0]!, e)
  return e

def World.env (w : World) (r : Name) : IO Environment := do
  if let some (_, e) := (← w.cache.get).find? (·.2.header.moduleNames.contains r) then return e
  w.load #[r]

def World.roots (w : World) (o : Opts) (dflt : List Name) : IO (Array (Name × Environment)) := do
  let given := o.all "--root" ++ o.all "--only"
  let rs := if given.isEmpty then dflt.toArray else given.map String.toName
  let todo ← rs.filterM fun r => return !(← w.cache.get).any (·.2.header.moduleNames.contains r)
  for g in ← w.groups todo do
    if (← (w.load g).toBaseIO) matches .error _ then
      for r in g do discard <| w.env r
  let mut out := #[]
  for r in rs do
    unless out.any (·.2.header.moduleNames.contains r) do out := out.push (r, ← w.env r)
  return out

def custom (o : Opts) : Bool := !(o.all "--root").isEmpty || !(o.all "--scan").isEmpty || o.scoped

def owners (envs : Array (Name × Environment)) : Array (Name × Environment) := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for (_, e) in envs do
    for m in e.header.moduleNames do
      if !seen.contains m then
        seen := seen.insert m
        out := out.push (m, e)
  return out

def selected (o : Opts) (envs : Array (Name × Environment)) (want : Name → Bool) : IO (Array (Name × Environment) × Array String) := do
  let scans := (o.all "--scan").map String.toName
  let all := owners envs
  if o.scoped then
    return (all.filter fun (m, _) => o.only.contains m && want m, #[])
  if custom o then
    return (all.filter fun (m, _) => if scans.isEmpty then want m else scans.any (·.isPrefixOf m), #[])
  let tree ← treeModules
  let inTree : NameSet := tree.foldl (·.insert ·) {}
  let got : NameSet := all.foldl (fun s (m, _) => s.insert m) {}
  let missing := tree.filter fun m => want m && !got.contains m
  let roots := ", ".intercalate (envs.map (·.1.toString)).toList
  return (all.filter fun (m, _) => inTree.contains m && want m,
    missing.map fun m => s!"{fileOf m}: module {m} is in the tree and no root ({roots}) imports it: add a root to SourceCheck.Layout")

structure Report where
  lines : Array String := #[]
  errors : Array String := #[]
  ok : String := ""

def readLines (f : String) : IO (Array String) := do
  if !(← FilePath.pathExists f) then return #[]
  return ((← IO.FS.readFile f).splitOn "\n").toArray.filter (· != "")

def readRaw (f : String) : IO (List String) := do
  if !(← FilePath.pathExists f) then return []
  return (← IO.FS.readFile f).splitOn "\n"

def hex16 (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

end SourceCheck
