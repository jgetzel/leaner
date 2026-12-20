module

public import Hpl.Front.Typed.Base
public import Lean.Compiler.LCNF.PhaseExt
import Gear.Graph
import Leaner.Annot.Ext
import Hpl.Front.Par
import Lean.Compiler.LCNF.Main
import Lean.Compiler.InitAttr
import Lean.Compiler.MetaAttr
import Lean.Compiler.LCNF.BaseTypes

open Leaner

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

def localRoots (env : Environment) : CoreM (Array Name) := do
  unless (postponedCompileDeclsExt.getState env).isEmpty do
    throwError "leaner: -Z typed requires base LCNF; disable compiler.postponeCompile"
  return ((baseExt.getState env).foldl (fun names n d =>
    if (d.value matches .code _) || (getInitFnNameFor? env n).isSome then names.push n else names) #[]).qsort Name.quickLt

structure BaseViews where
  publicEnv : Environment
  privateEnv : Environment

private def containsModule (env : Environment) (owner : Name) : Bool :=
  env.mainModule == owner || (env.getModuleIdx? owner).isSome

private def BaseViews.includes (v : BaseViews) (owner : Name) : Bool :=
  containsModule v.publicEnv owner || containsModule v.privateEnv owner

private def isOpaqueStub (d : Lean.Compiler.LCNF.Decl .pure) : Bool :=
  match d.value with
  | .extern e => e.entries == [.opaque]
  | .code _ => false

private def importedBase? (env : Environment) (idx : ModuleIdx) (name : Name) :
    Option (BaseSource × Lean.Compiler.LCNF.Decl .pure) := do
  let key : Lean.Compiler.LCNF.Decl .pure := { (default : Lean.Compiler.LCNF.Decl .pure) with name }
  let find (ds : Array (Lean.Compiler.LCNF.Decl .pure)) :=
    ds.binSearch key fun a b => Name.quickLt a.name b.name
  if env.header.moduleData[idx.toNat]!.isModule then
    if let some decl := find (baseExt.getModuleIREntries env idx) then return (.ir, decl)
  (find (baseExt.getModuleEntries env idx)).map (.olean, ·)

structure BaseOrigin where
  owner : Name
  env : Environment
  publicEnv : Environment

private structure LocatedBase extends BaseOrigin where
  entry? : Option (BaseSource × Lean.Compiler.LCNF.Decl .pure)
  info? : Option ConstantInfo
  targetView : Bool
  privateView : Bool

private def locate? (v : BaseViews) (target name : Name) (privateView : Bool) : Option LocatedBase := do
  let env := (if privateView then v.privateEnv else v.publicEnv).setExporting false
  let info? := env.find? name
  let idx? := env.getModuleIdxFor? name
  let imported := (idx? <|> env.getModuleIdx? target).bind fun i =>
    (importedBase? env i name).map (env.header.moduleNames[i.toNat]!, ·)
  let entry? := imported.map (·.2) <|> (baseExt.getState env |>.find? name).map (.local, ·)
  guard (info?.isSome || entry?.isSome)
  let owner := (imported.map (·.1) <|> idx?.map (env.header.moduleNames[·.toNat]!)).getD env.mainModule
  return { owner, env, publicEnv := v.publicEnv, entry?, info?, targetView := v.includes target, privateView }

private def LocatedBase.publicDecl? (x : LocatedBase) : Option (Lean.Compiler.LCNF.Decl .pure) := do
  let (_, d) ← x.entry?
  let env := x.publicEnv
  if let some idx := env.getModuleIdx? x.owner then
    if let some (_, exported) := importedBase? env idx d.name then return exported
  guard (env.mainModule == x.owner && isDeclPublic env d.name)
  let localDecl ← (baseExt.getState env).find? d.name
  return if isDeclTransparent env .base d.name then localDecl
    else { localDecl with value := .extern { entries := [.opaque] } }

private def LocatedBase.priority (x : LocatedBase) : List Nat :=
  let body := match x.entry? with
    | some (_, d) => if isOpaqueStub d then 1 else 2
    | none => 0
  [body, x.targetView.toNat, (x.env.mainModule == x.owner).toNat, x.info?.isSome.toNat, x.privateView.toNat]

private def consistentDecl (a b : Lean.Compiler.LCNF.Decl .pure) : Bool :=
  if isOpaqueStub a || isOpaqueStub b then a.toSignature == b.toSignature else a == b

def BaseOrigin.impureSig? (origin : BaseOrigin) (name : Name) : Option (Lean.Compiler.LCNF.Signature .impure) :=
  getSigCore? origin.env impureSigExt name <|>
    (impureExt.getState origin.env |>.find? name).map (·.toSignature)

private def resolve? (views : Array BaseViews) (target name : Name) : Except String (Option LocatedBase) := do
  let candidates := views.flatMap fun v => #[true, false].filterMap (locate? v target name)
  let candidates := candidates.qsort fun x y => compare x.priority y.priority == .gt
  let some chosen := candidates[0]? | return none
  let access := views.filter fun v => v.includes target && v.includes chosen.owner
  let localViews := access.filter (·.publicEnv.mainModule == target)
  let access := if localViews.isEmpty then access else localViews
  let chosen := match access[0]? with
    | none => chosen
    | some v => { chosen with publicEnv := v.publicEnv }
  for v in access[1:] do
    let other := { chosen with publicEnv := v.publicEnv }
    unless other.publicDecl? == chosen.publicDecl? &&
        getSigCore? v.publicEnv impureSigExt name == getSigCore? chosen.publicEnv impureSigExt name do
      throw s!"conflicting public access to `{chosen.owner}`"
  for x in candidates[1:] do
    unless x.owner == chosen.owner do
      throw s!"conflicting owners `{x.owner}` and `{chosen.owner}`"
    if let (some (_, a), some (_, b)) := (x.entry?, chosen.entry?) then
      unless consistentDecl a b do throw s!"conflicting base declarations from `{x.owner}`"
      if let (some p, some q) := (x.toBaseOrigin.impureSig? name, chosen.toBaseOrigin.impureSig? name) then
        unless p == q do throw s!"conflicting impure signatures from `{x.owner}`"
    if let (some a, some b) := (x.info?, chosen.info?) then
      unless a.levelParams == b.levelParams && a.type == b.type do throw s!"conflicting types from `{x.owner}`"
    if x.priority == chosen.priority then
      unless (!access.isEmpty || x.publicDecl? == chosen.publicDecl?) &&
          x.entry? == chosen.entry? && x.info? == chosen.info? &&
          x.toBaseOrigin.impureSig? name == chosen.toBaseOrigin.impureSig? name &&
          getInitFnNameFor? x.env name == getInitFnNameFor? chosen.env name &&
          isIOUnitInitFn x.env name == isIOUnitInitFn chosen.env name &&
          isMarkedMeta x.env name == isMarkedMeta chosen.env name do
        throw s!"ambiguous views of `{x.owner}`"
  return some chosen

private def declarationView (provider : BaseProvider) (d : Compiler.LCNF.Decl .pure) : Compiler.LCNF.Decl .pure :=
  if provider == .source then d else { d with value := .extern { entries := [.opaque] } }

def baseDeclEnv (views : Array BaseViews) (target : Name) (d : BaseDecl) : CoreM Environment := do
  let name := d.decl.name
  match resolve? views target name with
  | .ok (some x) =>
    let entry := x.entry?.map fun (src, decl) => (src, declarationView d.provider decl)
    unless x.owner == d.owner && entry == some (d.source, d.decl) do
      throwError "leaner: inconsistent declaration of `{name}` in `{d.owner}`"
    return x.env
  | .ok none => throwError "leaner: missing declaration of `{name}` in `{d.owner}`"
  | .error reason => throwError "leaner: metadata for `{name}` while importing `{target}`: {reason}"

def baseConstantEnv? (views : Array BaseViews) (target name : Name) : CoreM (Option (Environment × Name × ConstantInfo)) := do
  match resolve? views target name with
  | .ok (some x) => return x.info?.map (x.env, x.owner, ·)
  | .ok none => return none
  | .error reason => throwError "leaner: metadata for `{name}` while importing `{target}`: {reason}"

private def gatherModuleRoots (views : Array BaseViews) (target : Name) : Array BaseRoot := Id.run do
  let mut names : NameSet := {}
  for v in views do
    for env in #[v.publicEnv, v.privateEnv] do
      if env.mainModule == target then
        names := (baseExt.getState env).foldl (fun ns n _ => ns.insert n) names
      if let some idx := env.getModuleIdx? target then
        names := (baseExt.getModuleEntries env idx).foldl (fun ns d => ns.insert d.name) names
        names := (baseExt.getModuleIREntries env idx).foldl (fun ns d => ns.insert d.name) names
  return names.toList.toArray.map fun name => { name, reason := "final base declaration of the target module" }

private def requiredBy (target : Name) (use : BaseUse) : String :=
  let edge (caller : BaseCaller) (role : String) := s!"`{caller.name}` in module `{caller.owner}` ({role})"
  match use with
  | .root reason => s!"module `{target}` ({reason})"
  | .constant c => edge c "executable constant"
  | .constructor c => edge c "case alternative"
  | .helper c => edge c "lowering helper"
  | .initialization c => edge c "initializer"

private def failBase (target : Name) (d : BaseDemand) (owner : Option Name) (reason : String) : CoreM α :=
  let location := owner.map (fun n => s!" in module `{n}`") |>.getD ""
  throwError "leaner: base LCNF for `{d.name}`{location}, required by {requiredBy target d.use}: {reason}"

private def getBaseType (env : Environment) (info : ConstantVal) : CoreM Lean.Expr :=
  withEnv (env.setExporting false) (getOtherDeclBaseType info.name (info.levelParams.map Level.param))

private def intrinsicKind? (name : Name) (info : ConstantInfo) : Option BaseIntrinsicKind :=
  match info with
  | .quotInfo { kind := .ctor, .. } => some .quotMk
  | .axiomInfo _ => if name == ``Quot.lcInv then some .quotInv else none
  | _ => none

private def BaseDecl.dependencies (d : BaseDecl) : List Name :=
  d.refs.consts.toList ++ d.refs.helpers.toList

def BaseDecl.leanEntry (d : BaseDecl) : Except String BaseDecl := do
  let provider := BaseProvider.lean none
  let decl := declarationView provider d.decl
  let refs ← BaseRefs.ofDecl decl fun _ => .ok #[]
  return { d with provider, decl, refs }

private def BaseClosure.linkState (s : BaseClosure) (linkable : NameSet) (state : List Name) :
    Except String BaseClosure := do
  if state.isEmpty || linkable.isEmpty then return s
  let boundary (n : Name) (d : BaseDecl) := linkable.contains n && !d.checkBody
  let graph : Gear.Graph Name := s.decls.fold (init := {}) fun g n d =>
    if boundary n d || (d.importedGlobal s.moduleName && d.publicSignature?.isSome) then g
    else g.insert n d.dependencies
  let privateDeps := Gear.Graph.reachBack graph state
  let mut decls := s.decls
  for n in linkable do
    let some d := s.decls[n]? | throw s!"missing imported declaration `{n}`"
    unless boundary n d && d.dependencies.any privateDeps.contains do continue
    decls := decls.insert n (← d.leanEntry)
  let graph : Gear.Graph Name := decls.fold (init := {}) fun g n d =>
    g.insert n (d.dependencies ++ d.refs.ctors.toList ++ d.initializer?.toList)
  let live := Gear.Graph.reach graph (s.roots.toList.map (·.name))
  return { s with
    decls := decls.filter fun n _ => live.contains n
    ctors := s.ctors.filter fun n _ => live.contains n
    intrinsics := s.intrinsics.filter fun n _ => live.contains n }

abbrev BaseLink := Name → Compiler.LCNF.Decl .pure → Compiler.LCNF.Signature .impure → Nat → Option BaseProvider

def gatherBaseOrigins (target : Name) (views : Array BaseViews) (extraRoots : Array BaseRoot := #[])
    (extraRefs : Code .pure → Except String (Array Name) := fun _ => .ok #[])
    (providers : Array BaseDecl → Array BaseRoot := fun _ => #[])
    (link : BaseLink := fun _ _ _ _ => none) :
    CoreM (BaseProgram × Std.HashMap Name BaseOrigin) := do
  unless views.any (·.includes target) do
    throwError "leaner: base LCNF target module `{target}` is absent from the supplied environments"
  let mut origins : Std.HashMap Name BaseOrigin := {}
  let mut linkable : NameSet := {}
  let mut state := []
  let mut s := BaseClosure.start target (gatherModuleRoots views target ++ extraRoots)
  while true do
    let some (d, rest) := s.next | do
      let extra := providers s.decls.valuesArray
      if extra.isEmpty then break
      s := s.addRoots extra
      if s.todo.isEmpty then break
      continue
    s := rest
    if let some old := s.decls[d.name]? then
      if old.provider == .source && !(d.use matches .constructor _) then
        s := s.addDecl { old with checkBody := d.checkBody || old.checkBody }
        continue
    let origin ← match resolve? views target d.name with
      | .ok (some x) => pure x
      | .ok none => failBase target d none "no saved declaration or constant"
      | .error reason => failBase target d none reason
    let owner := origin.owner
    if let .constructor _ := d.use then
      let some (.ctorInfo ctor) := origin.info?
        | failBase target d (some owner) "no constructor descriptor"
      s := s.addCtor owner ctor
      continue
    if let some (.ctorInfo ctor) := origin.info? then
      s := s.addCtor owner ctor
      if origin.entry?.isNone then continue
    let some (source, decl) := origin.entry? | do
      if let some info := origin.info? then
        if let some kind := intrinsicKind? d.name info then
          let baseType ← getBaseType origin.env info.toConstantVal
          s := s.addIntrinsic { kind, info := info.toConstantVal, owner, baseType }
          continue
      failBase target d (some owner) "no saved base declaration"
    let initializer? := getInitFnNameFor? origin.env d.name
    let pub := origin.publicDecl?
    let publicSig := pub.bind fun _ => getSigCore? origin.publicEnv impureSigExt d.name
    let choice :=
      if owner != target && valueAnnotation d.name then some BaseProvider.annotation
      else if owner != target && !decl.params.isEmpty && initializer?.isNone &&
          !unlikelyAttr.hasTag origin.env d.name && ((decl.value matches .code _) || isOpaqueStub decl) &&
          pub.any (·.toSignature == decl.toSignature) then
        publicSig.bind (link owner decl · (s.depth + 1))
      else none
    let privateGlobal := owner != target && decl.params.isEmpty && publicSig.isNone
    if privateGlobal && initializer?.isSome then state := d.name :: state
    let checkBody := d.checkBody || (privateGlobal && initializer?.isNone) || noAllocAttr.hasTag origin.env d.name ||
      nonblockingAttr.hasTag origin.env d.name || fusedAttr.hasTag origin.env d.name || (Par.spec? d.name).isSome
    let provider := choice.getD .source
    let provider := if provider == .automatic && (checkBody || !d.ordinary decl.params.size) then .source else provider
    if choice.isSome && provider == .source then linkable := linkable.insert d.name
    if isOpaqueStub decl && provider == .source then
      failBase target d (some owner) "only an opaque signature is available"
    let startup? ← if owner == target && (initializer?.isSome || isIOUnitInitFn origin.env d.name) then do
      let some info := origin.info? | failBase target d (some owner) "missing initialization target"
      if initializer?.isSome && isIOUnitInitFn origin.env d.name then
        failBase target d (some owner) "conflicting initialization attributes"
      let payload := if initializer?.isSome then info.type else mkConst ``Unit
      let type ← withEnv origin.env (Meta.MetaM.run' (toLCNFType (mkApp (mkConst ``IO) payload)))
      pure (some { type, isMeta := isMarkedMeta origin.env d.name : InitAction })
    else pure none
    if let .extern e := decl.value then
      if e.entries.isEmpty && initializer?.isNone then
        failBase target d (some owner) "no extern contract or initializer"
    let decl := declarationView provider decl
    let refs ← match BaseRefs.ofDecl decl extraRefs with
      | .ok refs => pure refs
      | .error reason => failBase target d (some owner) reason
    origins := origins.insert d.name origin.toBaseOrigin
    s := s.addDecl {
      decl
      owner
      source
      publicSignature? := pub.map (·.toSignature)
      publicOpaque := pub.any isOpaqueStub
      initializer?
      startup?
      refs, provider, checkBody }
  let linked ← match s.linkState linkable state with
    | .ok linked => pure linked
    | .error why => throwError "leaner: linking imports of `{target}`: {why}"
  if linked.decls.size != s.decls.size then origins := origins.filter fun n _ => linked.decls.contains n
  return (linked.finish, origins)

def gatherBase (target : Name) (views : Array BaseViews) (extraRoots : Array BaseRoot := #[])
    (extraRefs : Code .pure → Except String (Array Name) := fun _ => .ok #[]) :
    CoreM BaseProgram :=
  return (← gatherBaseOrigins target views extraRoots extraRefs).1

end Hpl.Typed
