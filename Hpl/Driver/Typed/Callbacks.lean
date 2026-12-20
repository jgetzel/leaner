module

public import Hpl.Driver.Typed.Assemble
import Leaner.Annot.Ext
import Hpl.Front.Boundary
import Hpl.Front.Import.Code
import Hpl.Front.Rep

open Leaner

public section

namespace Hpl.Typed

open Lean

def gatherCallbacks (target : Name) (views : Array BaseViews) (o : Hpl.Options.Config) :
    CoreM (List Callback) := do
  let some v := views.find? (·.publicEnv.mainModule == target) | do
    for v in views do
      if let some idx := v.privateEnv.getModuleIdx? target then
        unless (cCallbackAttr.ext.getModuleEntries v.privateEnv idx).isEmpty do
          throwError "leaner: need the defining environment of `{target}` for C callbacks"
    return []
  let env := v.publicEnv
  let cx := Import.ImportCx.ofEnv o.front env
  withEnv env do return (← Import.cCallbacks { cx } {}).1

private def argumentLayout : CArg → Except String Ty
  | .val _ t _ | .cell _ t _ => pure t
  | .arr _ t .. | .ring _ t .. => pure (.arr t)
  | .sarr .. | .unit _ => pure .obj
  | .ref .. | .out .. | .str .. | .fn .. => throw "invalid callback argument"

private def checkCallback (p : LiftedProgram) (facts : Transport.Facts) (d : Hpl.Decl) (cb : Callback) :
    Except String Unit := do
  let n := cb.fn
  let some abi := facts.abi[n]? | throw "missing entry ABI"
  let some sig := p.signatures[n]? | throw "missing typed signature"
  let some ev := facts.nested? | throw "missing layout evidence"
  unless abi.exportsBody && !d.internal && d.global.isNone && !abi.attrs.isExtern &&
      d.nonblocking == abi.attrs.nonblocking && d.noAlloc == (abi.attrs.noAlloc || abi.attrs.nonblocking) do
    throw "expected a local function with its declared allocation and blocking attributes"
  let ps := sig.params.filter (·.role != .void)
  unless ps.size == cb.lps.length && ps.size == d.formals.length do throw "wrong callback arity"
  let mut args := cb.state.toList.map (·.1) ++ (← cb.args.mapM argumentLayout)
  for b in ps, q in d.formals, param in cb.lps, i in [:ps.size] do
    unless param.ty.sameRep q.tl.lay && param.borrow == q.borrowed && param.erased == (b.role != .value) do
      throw s!"inconsistent Lean ABI for parameter {i}"
    if param.erased then continue
    let arg :: rest := args | throw s!"missing C argument for parameter {i}"
    args := rest
    unless (Nested.knownLayout? ev.cx ev.memo b.view.storage).any (·.sameStorage arg) &&
        (Boundary.Site.callback.lay arg).sameRep param.ty do
      throw s!"inconsistent C layout of parameter {i} ({b.view.storage})"
  unless args.isEmpty do throw "extra callback arguments"
  unless cb.lret.sameRep d.ret.lay && (Boundary.Site.callback.lay cb.rty).sameRep cb.lret do
    throw "inconsistent Lean result ABI"
  let some result := Nested.knownLayout? ev.cx ev.memo sig.result.storage
    | throw s!"missing result layout for {sig.result.storage}"
  let ret := cb.ret.layout cb.args .obj
  if let some (st, _) := cb.state then
    let .struct key r := result | throw "missing state and result pair"
    let .struct _ pair := cb.rty | throw "missing callback pair layout"
    unless result.sameStorage (.struct key pair) && (r.fields.map Prod.snd).isEqv [st, ret] Ty.sameStorage do
      throw "inconsistent state or result layout"
  else unless result.sameStorage cb.rty && result.sameStorage ret do throw "inconsistent callback result layout"

def Assembled.withCallbacks (a : Assembled) (p : LiftedProgram) (facts : Transport.Facts)
    (callbacks : List Callback) : Except String Assembled := do
  if callbacks.isEmpty then return a
  let mut seen : Std.HashSet String := {}
  for cb in callbacks do
    if seen.contains cb.sym then throw s!"duplicate callback symbol {cb.sym}"
    seen := seen.insert cb.sym
    let some d := a.program.decls.find? (·.name == cb.fn) | throw s!"missing callback body for `{cb.fn}`"
    (checkCallback p facts d cb).mapError fun e => s!"@[c_callback {cb.sym}] `{cb.fn}`: {e}"
  return { a with program := { a.program with callbacks } }

end Hpl.Typed
