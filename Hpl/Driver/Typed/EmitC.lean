module

public import Hpl.Driver.Typed.Mid
import Hpl.Back.EmitC.Decl
import Hpl.Back.EmitC.Interop
import Hpl.Back.EmitC.Names
import Hpl.Front.IR.ClosureAbi

public section

namespace Hpl.Typed

open Lean

structure CBatch extends Mid.Mid where
  moduleName : Name
  opts : Hpl.Options.Config
  runtimes : Std.HashMap Name Abi.Runtime
  importInits : Array ImportedInit
  localInits : Array LocalInit
  callbacks : List Callback
  mismatches : Array String

private def checkFn (out : C.DeclOut) (sym : String) (ps : List C.Ty) (ret : C.Ty) :
    Except String Unit := do
  let some f := out.fns.find? (·.sym == sym) | throw s!"missing entry {sym} of `{out.name}`"
  unless f.link.scope == .leanExport && f.ret == ret && f.params.map (·.1) == ps do
    throw s!"wrong C ABI for entry {sym} of `{out.name}`"

private def Batch.withAuxiliaries (b : Batch) (unit : C.CUnit) : Except String C.CUnit := do
  if b.auxiliaries.isEmpty then return unit
  let decls ← unit.decls.mapM fun out => do
    let some aux := b.auxiliaries[out.name]? | return out
    let target ← b.assembled.entries.symOf out.name
    let params := aux.params.zipIdx.map fun ((t, _), i) => (EmitC.cTyC0 t, s!"a{i}")
    let args ← aux.arguments.mapM fun pos => do
      let some i := pos | return (C.Ty.obj, EmitC.boxLitE 0)
      let some (ty, x) := params[i]? | throw s!"invalid argument {i} of `{aux.name}`"
      return (ty, C.Expr.var x)
    let ret := EmitC.cTyC0 aux.result
    checkFn out target (args.map Prod.fst) ret
    let f : C.Fn := { link := { scope := .leanExport }, sym := aux.symbol, ret, params, locals := []
                      body := [.retCall false (EmitC.cfn target) (args.map Prod.snd)] }
    let fs ← match aux.boxed? with
      | none => pure [f]
      | some bs => do pure [f, ← EmitC.boxedFunction aux.name f bs aux.params aux.voids aux.result]
    return { out with
      items := out.items ++ fs.map C.Item.fn
      protos := out.protos ++ fs.map fun g => .proto g.link g.ret g.sym g.params }
  return { unit with decls }

private def checkGlobal (out : C.DeclOut) (sym : String) (ret : C.Ty) (g : C.Global) :
    Except String Unit := do
  unless g.sym == sym && g.ty == ret && out.items.any (fun
      | .global link ty s _ => link.scope == .leanExport && s == sym && ty == ret
      | _ => false) do
    throw s!"wrong C ABI for global {sym} of `{out.name}`"
  if let some init := g.init then
    unless out.fns.any (fun f => f.sym == init && f.params.isEmpty && f.ret == ret) do
      throw s!"missing initializer {init} of `{out.name}`"

private def definition? : C.Item → Option String
  | .fn f => some f.sym
  | .global link _ sym _ => if link.scope == .extern then none else some sym
  | .proto .. | .staticAssert .. => none

private def checkTrampoline (v : PassCache.Value) (cb : Callback)
    (defined : Std.HashMap String Name) : Except String (Std.HashMap String Name) := do
  unless v.names.contains cb.fn do throw s!"missing callback root `{cb.fn}`"
  let (header, _) ← EmitC.cbProto cb
  unless header.all v.unit.head.contains do throw s!"missing callback declaration for {cb.sym}"
  let [fn] := (C.Item.fns (v.unit.tail.flatMap C.Top.items)).filter (·.sym == cb.sym)
    | throw s!"missing or repeated callback entry {cb.sym}"
  let mut defined := defined
  for item in header.flatMap C.Top.items do
    let .proto link ret sym ps := item | continue
    if let some n := defined[sym]? then throw s!"`{n}` and callback `{cb.fn}` both provide {sym}"
    defined := defined.insert sym cb.fn
    if sym == fn.sym then
      unless link == fn.link && ret == fn.ret && ps.map Prod.fst == fn.params.map Prod.fst do
        throw s!"wrong C ABI for callback {cb.sym} of `{cb.fn}`"
  unless defined.contains cb.sym do throw s!"missing callback prototype for {cb.sym}"
  return defined

private def Assembled.checkEntries (a : Assembled) (v : PassCache.Value) : Except String Unit := do
  unless a.program.entry? == v.entry? do throw "changed program entry"
  let mut defined : Std.HashMap String Name := {}
  let mut outputs : Std.HashMap Name C.DeclOut := {}
  for out in v.unit.decls do
    if outputs.contains out.name then throw s!"duplicate C output for `{out.name}`"
    outputs := outputs.insert out.name out
    for i in out.all do
      let some sym := definition? i | continue
      if let some n := defined[sym]? then throw s!"`{n}` and `{out.name}` both define {sym}"
      defined := defined.insert sym out.name
  for cb in a.program.callbacks do
    defined ← checkTrampoline v cb defined
  let globals := v.unit.globals.foldl (fun m g => m.insert g.name g) ({} : Std.HashMap Name C.Global)
  let boxed := Std.HashMap.ofList a.entries.boxed
  for d in a.program.decls do
    if d.internal then continue
    let some out := outputs[d.name]? | throw s!"missing C output for `{d.name}`"
    let sym ← a.entries.symOf d.name
    let ret := EmitC.cTyC0 d.ret.lay
    if d.global.isSome then
      let some g := globals[d.name]? | throw s!"missing C global for `{d.name}`"
      checkGlobal out sym ret g
      if d.global == some .init && (g.init.isSome || out.items.any (fun
          | .global _ _ s (some _) => s == sym
          | _ => false)) then throw s!"unexpected value initializer for IO-filled global `{d.name}`"
    else
      checkFn out sym (d.params.map (EmitC.cTyC0 ·.2.lay)) ret
      if let some bs := boxed[d.name]? then
        let arity := d.params.length + d.voids.length
        checkFn out bs (if arity > maxClosureArgs then [.ptr .obj] else List.replicate arity .obj) .obj
  for init in a.localInits do
    let some out := outputs[init.action]? | throw s!"missing C initializer `{init.action}`"
    checkFn out init.symbol [] .obj
  for (sym, provider) in v.links do
    if let some n := defined[sym]? then throw s!"`{n}` shadows imported `{provider}` at {sym}"

def Batch.checked (b : Batch) (index : Abi.Index) (m : Mid.Mid) : Except Mid.Err CBatch := do
  let moduleName := b.front.modName
  let checked := do
    let reserved := NameSet.ofList b.front.pre.hplNames
    if let some n := m.value.made.find? reserved.contains then throw s!"generated name `{n}` already belongs to Lean"
    let reads := NameSet.ofList m.value.reads.toList
    let unit ← b.withAuxiliaries m.value.unit
    let value := { m.value with unit, links := b.imports.filter (reads.contains ·.2) }
    b.assembled.checkEntries value
    return { m with
      value, moduleName, opts := b.opts, runtimes := index.runtimes, mismatches := b.mismatches,
      callbacks := b.assembled.program.callbacks, importInits := b.assembled.importInits, localInits := b.assembled.localInits : CBatch }
  checked.mapError fun e => { msg := .text s!"leaner: typed batch `{moduleName}`: {e}", checks := m.checks, outs := m.outs }

def Batch.emitC (b : Batch) (index : Abi.Index := {}) : Except Mid.Err CBatch := do
  let st ← b.stage index
  b.checked index (← Mid.mid b.lib st.front st.opts)

end Hpl.Typed
