module

public import Hpl.Driver.Driver.Startup
public import Hpl.Driver.Typed.EmitC
import Hpl.Front.CSym
import Lean.Compiler.InitAttr
import Lean.Compiler.MetaAttr
import Lean.Compiler.ModPkgExt

public section

namespace Hpl.Typed

open Lean

private def CBatch.requiredInits (b : CBatch) (views : BaseViews) (refs : Std.HashSet String) :
    Except String NameSet := do
  let env := views.publicEnv
  let priv := views.privateEnv
  let mut links : Std.HashMap String Name := {}
  for (s, n) in b.value.links do
    if let some prev := links[s]? then throw s!"duplicate providers `{prev}` and `{n}` for {s}"
    links := links.insert s n
  let mut required : NameSet := {}
  for c in b.importInits do
    unless refs.contains c.symbol do continue
    unless links[c.symbol]? == some c.name && (← CSym.symbolIn env priv c.name) == c.symbol do
      throw s!"missing or inconsistent link for imported constant `{c.name}` at {c.symbol}"
    let some idx := env.getModuleIdx? c.owner
      | throw s!"missing module `{c.owner}` for imported constant `{c.name}`"
    let some src := priv.getModuleIdxFor? c.name
      | throw s!"missing defining module of imported constant `{c.name}`"
    unless priv.header.moduleNames[src.toNat]? == some c.owner && env.getModuleIdxFor? c.name == some idx &&
        env.getModulePackageByIdx? idx == priv.getModulePackageByIdx? src do
      throw s!"inconsistent owner `{c.owner}` for imported constant `{c.name}`"
    unless getInitFnNameFor? priv c.name == c.initializer? do
      throw s!"inconsistent initializer for imported constant `{c.name}` from `{c.owner}`"
    unless isMarkedMeta env c.name == isMarkedMeta priv c.name do
      throw s!"inconsistent initialization phase for imported constant `{c.name}` from `{c.owner}`"
    required := required.insert c.name
  return required

private def CBatch.checkSteps (b : CBatch) (plan : Driver.InitPlan) : Except String Unit := do
  let mut globals : Std.HashMap String C.Global := {}
  for g in b.value.unit.globals do
    if globals.contains g.sym then throw s!"duplicate global {g.sym}"
    globals := globals.insert g.sym g
  let mut actions : Std.HashMap String LocalInit := {}
  for init in b.localInits do
    let sym := (init.global?.map Prod.snd).getD init.symbol
    if actions.contains sym then throw s!"repeated IO initialization of {sym}"
    actions := actions.insert sym init
  for (isMeta, step) in plan.steps do
    match step with
    | .value sym ty init =>
      let some g := globals[sym]? | throw s!"missing or already initialized global {sym}"
      unless g.ty == ty && g.init == some init do throw s!"wrong initializer {init} for {sym}"
      globals := globals.erase sym
    | .run fn =>
      let some init := actions[fn]? | throw s!"unexpected or repeated IO initializer {fn}"
      unless init.isMeta == isMeta && init.global?.isNone do throw s!"wrong IO action {fn}"
      actions := actions.erase fn
    | .fill sym ty fn =>
      let some g := globals[sym]? | throw s!"missing or already initialized global {sym}"
      let some init := actions[sym]? | throw s!"missing IO initializer contract for {sym}"
      unless init.isMeta == isMeta && init.symbol == fn && init.global? == some (g.name, sym) &&
          g.ty == ty && g.init.isNone do
        throw s!"wrong IO initializer {fn} for {sym}"
      globals := globals.erase sym
      actions := actions.erase sym
  if let some g := b.value.unit.globals.find? (fun g => g.init.isSome && globals.contains g.sym) then
    throw s!"missing initialization order for global `{g.name}`"
  if let some fn := actions.keys.min? then throw s!"missing initialization order for IO action {fn}"

def CBatch.startup (b : CBatch) (views : BaseViews) (hplRt : Bool) :
    Except String (Assemble.Ours × Array Closed.Rec) := do
  let env := views.publicEnv
  unless env.mainModule == b.moduleName do
    throw s!"leaner: need the defining environment of `{b.moduleName}` for startup"
  let unit := Driver.moduleUnit b.moduleName b.value
  let refs := unit.refs
  let required ← b.requiredInits views refs
  let plan ← Driver.gatherStartup env views.privateEnv b.moduleName b.value refs hplRt required
  b.checkSteps plan
  return plan.assemble unit

end Hpl.Typed
