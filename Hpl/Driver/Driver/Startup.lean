module

public import Hpl.Back.Assemble
public import Hpl.Back.Startup
public import Hpl.Driver.PassCache
import Gear.Dedup
import Hpl.Back.Rt
import Hpl.Front.CSym
import Hpl.Front.Import.Clone
import Lean.Compiler.ClosedTermCache
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.SimpleGroundExpr
import Lean.Compiler.MetaAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.NameMangling

public section

namespace Hpl.Driver

open Lean Compiler.LCNF

structure InitUses where
  runtime : Bool := false
  metaImport : Bool := false
  metaDecl : Bool := false

structure InitModule where
  name : Name
  pkg? : Option PkgId
  split : Bool
  uses : InitUses := {}

private def InitModule.fn (m : InitModule) (phase : IRPhases := .all) : String :=
  mkModuleInitializationFunctionName m.name m.pkg? (if m.split then phase else .all)

private def InitModule.importFn (m : InitModule) (phase : IRPhases) : String :=
  m.fn (if phase == .all && m.uses.metaDecl then .all else .runtime)

private def InitModule.calls (m : InitModule) (phase : IRPhases) : List String :=
  match phase with
  | .runtime => if m.uses.runtime then [m.fn .runtime] else []
  | .comptime =>
    (if m.uses.metaImport then [m.fn .runtime] else []) ++
    (if m.uses.metaDecl then [m.fn .comptime] else [])
  | .all => [m.importFn .all]

private def InitModule.direct (m : InitModule) : Bool :=
  !Startup.toolchain m.name && !Import.hplOwnLib m.name

structure InitPlan where
  target : InitModule
  imports : Array (InitModule × Bool)
  referenced : Array InitModule
  toolchain : Array InitModule
  steps : Array (Bool × Startup.Step)
  rt : Option String

def InitPlan.assemble (p : InitPlan) (unit : Assemble.Ours) : Assemble.Ours × Array Closed.Rec :=
  let target := p.target
  let importCall (ph : IRPhases) (i : InitModule × Bool) : Option String := do
    guard ((ph == .comptime && !Startup.toolchain i.1.name || i.1.direct) && (ph == .all || i.2 == (ph == .comptime)))
    return i.1.importFn ph
  let phase (ph : IRPhases) : Startup.Phase :=
    { fn := target.fn ph, flag := s!"_G_{mkModuleInitializationPrefix ph}initialized"
      rt := if ph == .comptime then none else p.rt
      calls := Gear.dedup (p.imports.toList.filterMap (importCall ph) ++ p.referenced.toList.flatMap (·.calls ph))
      steps := (p.steps.filter fun (m, _) => ph == .all || (ph == .comptime) == m).toList.map (·.2) }
  let phases := if target.split then
      let rt := phase .runtime
      let ct := phase .comptime
      [rt, ct, { fn := target.fn, flag := "_G_initialized", calls := Gear.dedup (p.imports.toList.map (·.1.fn)) ++ [rt.fn, ct.fn] }]
    else [phase .all]
  let init : Startup.Init := { phases, local_ := if unit.plan.isSome then .hidden else .static }
  let rs : Array Closed.Rec := (if p.rt == some "lean_initialize" then #[{ kind := "init", fn := .anonymous, fields := [("init", "lean_initialize"), ("module", "*")] }] else #[]) ++
    p.toolchain.flatMap fun m =>
      let calls := if target.split then m.calls .runtime ++ m.calls .comptime else m.calls .all
      (Gear.dedup calls).toArray.map fun fn =>
        { kind := "init", fn := .anonymous, fields := [("init", fn), ("module", mkModuleInitializationStem m.name m.pkg?)] }
  ({ unit with start := init.tops }, rs)

private def importInits (env : Environment) (links : Std.HashMap String Name) (refs : Array String)
    (required : NameSet := {}) (providers : Std.HashMap String (Name × Name) := {})
    (initial : Std.HashMap Nat InitUses := {}) (runtime : Bool := false) :
    Except String (Std.HashMap Nat InitUses) := do
  let mut out := initial
  for s in refs do
    let provider := providers[s]?
    let some n := provider.map Prod.fst <|> links[s]? | continue
    let source := env.getModuleIdxFor? n
    let worker ← provider.mapM fun (_, m) => do
      let some i := env.getModuleIdx? m | throw s!"leaner: missing module `{m}` for worker {s}"
      return i
    let some i := worker <|> source | continue
    if worker.isNone && !required.contains n && (isExtern env n || isSimpleGroundDecl env n || isClosedTermName env n) then continue
    let uses := out.getD i.toNat {}
    if source == some i && isMarkedMeta env n then
      if runtime && env.header.isModule then
        throw s!"leaner: runtime symbol {s} requires the meta declaration `{n}`"
      out := out.insert i.toNat { uses with metaDecl := true }
    else
      let phases := if runtime then IRPhases.runtime else if !env.header.isModule then .all else env.header.modules[i.toNat]!.irPhases
      out := out.insert i.toNat { uses with
        runtime := uses.runtime || phases != .comptime, metaImport := uses.metaImport || phases != .runtime }
  return out

def moduleUnit (modName : Name) (v : PassCache.Value) : Assemble.Ours :=
  { unit := v.unit, plan := v.plan, copies := v.copies, sfx := modName.mangle "" }

def gatherStartup (env penv : Environment) (modName : Name) (v : PassCache.Value)
    (refs : Std.HashSet String) (hplRt : Bool) (required : NameSet := {})
    (providers : Std.HashMap String (Name × Name) := {}) : Except String InitPlan := do
  let globals : Std.HashMap Name C.Global := v.unit.globals.foldl (fun m g => m.insert g.name g) {}
  let sigs := impureSigExt.getState env
  let stepOf (n : Name) : Except String (Option Startup.Step) := do
    if isIOUnitInitFn env n then return some (.run (← CSym.symbolIn env penv n))
    if (sigs.find? n).any (!·.params.isEmpty) then return none
    match getInitFnNameFor? env n with
    | some f =>
      let some g := globals[n]? | throw s!"leaner: `{n}` has the initialiser `{f}`, but hpl defines no global for it"
      return some (.fill g.sym g.ty (← CSym.symbolIn env penv f))
    | none => return globals[n]?.bind fun g => g.init.map (.value g.sym g.ty ·)
  let mut steps := #[]
  for n in (declOrderExt.getState env).1.reverse do
    if let some s ← stepOf n then steps := steps.push (isMarkedMeta env n, s)
  let syms := v.links.foldl (fun m (s, n) => m.insert s n) (CSym.exports env)
  let refMods ← importInits env syms refs.toArray required providers
  let allMods ← if hplRt then pure refMods else
    importInits env syms Startup.runtimeCallsInit.toArray (initial := refMods) (runtime := true)
  let moduleOf (m : Name) : Except String InitModule := do
    let some i := env.getModuleIdx? m | throw s!"leaner: missing imported module `{m}`"
    let some data := env.header.moduleData[i]? | throw s!"leaner: missing module data for `{m}`"
    return { name := m, pkg? := env.getModulePackageByIdx? i, split := data.isModule, uses := allMods.getD i.toNat {} }
  let imports ← env.imports.mapM fun imp => do return (← moduleOf imp.module, imp.isMeta)
  let mut referenced := #[]
  let mut toolchain := #[]
  for i in allMods.keysArray.qsort (· < ·) do
    let some name := env.header.moduleNames[i]? | throw s!"leaner: invalid initialization module index {i}"
    let m ← moduleOf name
    referenced := referenced.push m
    if let some uses := refMods[i]? then
      if Startup.toolchain name then toolchain := toolchain.push { m with uses }
  let needsLean := Rt.needsCpp refs || toolchain.any (fun m => (`Lean).isPrefixOf m.name && (!env.header.isModule || m.uses.runtime))
  let rt := if needsLean && !(`Lean).isPrefixOf modName then some "lean_initialize"
            else if hplRt then none else some "lean_initialize_runtime_module"
  return { target := { name := modName, pkg? := env.getModulePackage?, split := env.header.isModule },
           imports, referenced, toolchain, steps, rt }

end Hpl.Driver
