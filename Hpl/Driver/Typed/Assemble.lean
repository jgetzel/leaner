module

public import Hpl.Driver.Typed.Layout
public import Hpl.Front.Typed.Assemble
import Hpl.Front.Import.Code
import Hpl.Front.Import.Layout
import Hpl.Front.Import.Lty
import Hpl.Front.TargetIR
import Hpl.Front.Rep
import Hpl.Pass.Assume
import Hpl.Pass.Layout
import Hpl.Pass.Wf
import Std.Data.HashMap.AdditionalOperations

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

private def gatherContract (p : LiftedProgram) (sig : Signature) : CoreM Emit.Contract := do
  let n := sig.name
  let source := p.specializations.getD n n
  let original := p.signatures[source]?.getD sig
  let (modes, result, _) ← Import.LeanM.run (Import.readModes source original.params.size)
  let modes := if n == source then modes else
    let byId := (original.params.zip modes).foldl (fun m (b, mode) => m.insert b.fvarId mode) ({} : FVarIdMap Mode)
    sig.params.map fun b => (byId.get? b.fvarId).getD {}
  let abi? := p.input.abi[n]?.bind fun a =>
    if a.attrs.isLocal || !p.bodies.contains n then a.impureSig? <|> a.publicSig? else none
  let params ← sig.params.mapIdxM fun i b => do
    let borrow := (abi?.bind (·.params[i]?)).map (·.borrow) |>.getD b.borrow
    let copyable ← Import.LeanM.run (Import.copyableType b.view.storage)
    let mode := modes[i]?.getD {}
    let refusal? ← if mode.unique && !copyable then
        some <$> Import.LeanM.run (Import.copyRefusal source "unique" s!"parameter `{b.binderName}`" b.view.storage)
      else pure none
    return { mode, borrow, copyable, refusal? : Emit.Param }
  return { params, result }

def LayoutSources.gatherAssemblySources (a : LayoutSources) (target : Target.Target) :
    CoreM (Assembly × Std.HashMap Name Environment) := do
  let p := a.sites.program
  let mut types := #[erasedExpr, anyExpr]
  for (_, sig) in p.signatures do
    for b in sig.params do
      if b.role == .value then types := types.push b.view.storage
    if sig.result.role == .value then types := types.push sig.result.storage
  let a ← a.withTypes types
  let heads := a.heads
  let envs := a.envs
  let keys := a.keys
  let cx := a.ctx target.layout
  let mut keyData := #[]
  let mut cstructs := #[]
  let inputs : Import.Layout.Inputs := {
    pol := a.pol.flags, tgt := cx.tgt, unboxed := cx.decls.unboxed, cAbi := cx.decls.cAbi }
  for h in heads do
    let some env := envs[h.name]?
      | throwError "leaner: missing type head `{h.name}`"
    if let some data ← withEnv env (Import.LeanM.run (Import.dataOf? h.name)) then
      keyData := keyData.push data
    if h.cAbi then cstructs := cstructs.push (← withEnv env (Import.cStruct inputs h.name))
  let table ← match keys.imageTable cx (Ty.Data.index keyData.toList) with
    | .ok table => pure table
    | .error e => throwError "leaner: cannot plan layouts of `{p.input.base.moduleName}`: {e}"
  let mut contracts := {}
  let mut casts : NameSet := {}
  let mut generated : NameSet := {}
  let mut sources : Std.HashMap Name Environment := {}
  let mut cffi := {}
  for d in p.input.base.decls do
    let n := d.decl.name
    let env ← baseDeclEnv a.views p.input.base.moduleName d
    sources := sources.insert n env
    let some entry := p.input.abi[n]? | throwError "leaner: missing ABI metadata for `{n}`"
    let some sym := entry.attrs.cffi | continue
    let some abi := entry.impureSig? <|> entry.publicSig? | throwError "leaner: missing C FFI signature of `{n}`"
    let inp : Import.ImportIn := { cx := { cfg := { toLayoutPolicy := a.pol.flags, target }, layout := inputs } }
    let (e, _) ← withEnv env (Import.runLib inp {} n (Import.cffiOf n sym abi))
    cffi := cffi.insert n e.kind
  let workers := p.workerOrigins
  for n in p.signatures.keys.mergeSort Name.quickLt do
    let some sig := p.signatures[n]? | throwError "leaner: missing signature of `{n}`"
    let root := workers.getD n n
    let some env := sources[root]? | throwError "leaner: missing base owner `{root}` for `{n}`"
    contracts := contracts.insert n (← withEnv env (gatherContract p sig))
    if !sig.safe || Import.unsafeOrigin env root then casts := casts.insert n
    if isAuxRecursor env (Prim.base root) then generated := generated.insert n
  let mut copySpines := {}
  for (n, t) in keys.copies do
    if copySpines.contains t then continue
    let some env := (t.consumeMData.getAppFn.constName?.bind (envs[·]?)) <|> sources[workers.getD n n]?
      | throwError "leaner: missing environment for copy in `{n}`"
    let sp ← withEnv env (Import.LeanM.run (Import.copySpine n t))
    copySpines := copySpines.insert t sp
  let (places, ldata) ← match p.input.types.places (types ++ table.facts.layouts.keys.toArray) with
    | .ok result => pure result
    | .error e => e.throw
  return ({
    emit := { target, facts := { table.facts with cffi }, contracts, copySpines }, heads, places, ldata
    keyData := keyData.toList, cstructs := cstructs.toList, casts, generated }, sources)

def gatherAssembly (a : SiteAnalysis) (views : Array BaseViews) (target : Target.Target)
    (pol : Hpl.Layout.Policy) : CoreM Assembly := do
  return (← (← gatherLayoutSources a views pol).gatherAssemblySources target).1

def SiteAnalysis.assemble (a : SiteAnalysis) (cfg : Assembly) (roots : Array Name)
    (finish : Assembled → Except String Assembled := pure) : Except String (Except Refusals Assembled) := do
  let result ← match ← a.emitProgram cfg roots with
    | .ok emitted => finish emitted
    | .error rs => return .error rs
  let target := cfg.emit.target
  let program := Assume.resolve result.program
  let program := Rep.stampProgram (if target.bits == 64 then program else Target.lowerLits target.bits program)
  Wf.check true program
  let bad := Check.program none (Hpl.Layout.beforeUnbox program) true
  unless bad.isEmpty do return .error (bad.map fun (n, reason) => (n, .cannot (toString n) reason))
  if let some f := Target.refusal32? target program then return .error #[(f.fnName, f)]
  return .ok { result with program }

end Hpl.Typed
