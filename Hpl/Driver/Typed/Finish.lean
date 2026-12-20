module

public import Hpl.Driver.Driver.Finish
public import Hpl.Driver.Typed.Startup
import Hpl.Front.CSym
import Hpl.Front.Import.Code
import Lean.Compiler.ExportAttr

public section

namespace Hpl.Typed

open Lean

open Compiler.LCNF in
private def CBatch.unsupported (b : CBatch) (env : Environment) : Std.HashMap String Name := Id.run do
  if b.opts.link.roots.isEmpty && b.opts.link.ffi.isEmpty then return {}
  let mut provided : Std.HashSet String := {}
  for out in b.value.unit.decls do
    for f in out.fns do
      if f.link.scope == .leanExport then provided := provided.insert f.sym
  let mut missing := {}
  for (n, d) in (impureExt.getState env).toArray do
    unless !d.params.isEmpty && (d.value matches .code _) && isDeclPublic env n do continue
    let .ok sym := CSym.symbol env n | continue
    unless provided.contains sym do missing := missing.insert sym n
  return missing

def CBatch.finish (b : CBatch) (io : Hpl.Io.Ctx) (views : BaseViews) (hpl : String) (ffiIn : Array (Array Gear.Elf.Obj × Bool))
    (tick : String → CoreM Unit := fun _ => pure ()) (scope : Option NameSet := none) : CoreM Driver.CompileResult := withEnv views.publicEnv do
  let o := b.opts
  let modName := b.moduleName
  let hplRt := o.link.runtime == .leaner
  unless hplRt == o.front.rtHpl do throwError "leaner: inconsistent runtime for typed batch `{modName}`"
  if b.value.entry?.isNone && (← Compiler.LCNF.getLocalImpureDecl? Import.entryName).isSome then
    throwError "leaner: missing main entry in typed batch `{modName}`"
  if hplRt && b.value.entry?.isSome && !b.value.names.contains Import.uncaughtName then
    throwError "leaner: missing uncaught exception entry in typed batch `{modName}`"
  let attrs ← Import.cCallbackNames
  unless attrs.length == b.callbacks.length do throwError "leaner: changed callbacks for typed batch `{modName}`"
  for (f, sym, sig, k) in attrs, cb in b.callbacks do
    let sameLib := match cb.lib with
      | none => sig.isEmpty && k == 1
      | some lib => cFnSplit sig == some ("void", lib.params) && k == lib.factor
    unless f == cb.fn && sym.toString == cb.sym && sameLib do
      throwError "leaner: inconsistent typed callback contract for `{f}` at {sym}"
  for (n, sym) in (exportAttr.ext.getState views.publicEnv).2.toList do
    unless b.value.names.contains n do throwError "leaner: missing typed export of `{n}` at {sym}"
  Driver.checkMade views.publicEnv views.privateEnv b.value.made
  let startup ← match b.startup views hplRt with
    | .ok result => pure result
    | .error e => throwError "leaner: typed startup for `{modName}`: {e}"
  let link : Driver.LinkContext := {
    io, runtimes := b.runtimes, o, hpl, modName, ffiIn, tick, unsupported := b.unsupported views.publicEnv }
  if o.out.explain then for l in b.value.abiConversions ++ b.mismatches do Hpl.Io.eline l
  link.finish b.value startup scope b.value.abiConversions b.mismatches

end Hpl.Typed
