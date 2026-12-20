module

public import Hpl.Driver.Typed.Input
public import Hpl.Front.Typed.Layout
import Hpl.Front.Layout.Heads
import Lean.Util.FoldConsts

public section

namespace Hpl.Typed

open Lean

structure LayoutSources where
  private mk ::
  sites : SiteAnalysis
  views : Array BaseViews
  pol : Hpl.Layout.Policy
  keys : StorageKeys
  heads : List Hpl.TypeHead
  envs : Std.HashMap Name Environment

private def LayoutSources.extend (a : LayoutSources) (names : List Name) : CoreM LayoutSources := do
  let target := a.keys.input.base.moduleName
  let mut todo := names
  let mut envs := a.envs
  let mut heads := #[]
  while let n :: rest := todo do
    todo := rest
    if envs.contains n then continue
    let some (env, owner, _) ← baseConstantEnv? a.views target n
      | throwError "leaner: missing layout metadata for `{n}` while importing `{target}`"
    if let some impl := a.keys.input.types.heads[n]?.bind (·.implementation) then todo := impl :: todo
    let head ← withEnv env (Hpl.Layout.headOf a.pol n)
    if let some e := head.trivialFail then throwError "leaner: layout of `{n}` in `{owner}`: {e}"
    for ctor in head.ctors do
      if let some e := ctor.fail <|> ctor.fieldsFail then throwError "leaner: layout of `{n}` in `{owner}`: {e}"
      todo := ctor.heads ++ todo
    heads := heads.push head
    envs := envs.insert n env
  if heads.isEmpty then return a
  let sorted := (heads ++ a.heads.toArray).qsort fun a b => a.name.quickLt b.name
  return { a with heads := sorted.toList, envs }

private def addHeads (ns : List Name) (t : Lean.Expr) : List Name :=
  t.foldConsts ns fun n acc => n :: acc

def gatherLayoutSources (sites : SiteAnalysis) (views : Array BaseViews) (pol : Hpl.Layout.Policy) :
    CoreM LayoutSources := do
  let keys ← match sites.storageKeys with
    | .ok keys => pure keys
    | .error e => throwError "leaner: storage types of `{sites.program.input.base.moduleName}`: {e}"
  let names := keys.entries.foldl (fun ns entry => addHeads ns entry.1) Hpl.Layout.madeHeads
  LayoutSources.extend ⟨sites, views, pol, keys, [], {}⟩ names

def LayoutSources.withTypes (a : LayoutSources) (types : Array Lean.Expr) : CoreM LayoutSources :=
  a.extend (types.foldl addHeads [])

def LayoutSources.ctx (a : LayoutSources) (tgt : Gear.Layout.Data) : Hpl.Layout.Ctx :=
  { tgt, pol := a.pol, decls := .ofHeads a.heads }

end Hpl.Typed
