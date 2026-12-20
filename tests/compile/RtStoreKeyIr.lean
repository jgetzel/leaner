import Hpl.Front.Import.Rt
import Hpl.Front.Import.Code
import Hpl.Front.Import.Layout
import Hpl.Check.OracleKey
open Lean

def readOk : List (Name × String) :=
  let env := "read from the environment: Import.isolated sets HplRt's, imported once per environment from the modules whose lake .hash files are in the key (Import.rtStore?)"
  [(`Leaner.cLayoutAttr, env), (`Leaner.unboxedAttr, env), (`Leaner.cFfiAttr, env), (`fusedAttr, env), (`coldAttr, env), (`nonblockingAttr, env),
   (`noAllocAttr, env), (`unlikelyAttr, env),
   (`Hpl.Import.logicalLibExt, env ++ "; CSimpLogical (Driver.compileRetrying) sets it in the program's environment, never in HplRt's")]

#eval show CoreM Unit from do
  let env ← getEnv
  let some alone := env.constants.toList.findSome? fun (n, _) => if n != `Hpl.Import.importAlone && privateToUserName n == `Hpl.Import.importAlone then some n else none
    | throwError "RtStoreKeyIr: Hpl.Import.importAlone is not defined"
  let iso := env.constants.toList.filterMap fun (n, _) => if (`Hpl.Import.isolated).isPrefixOf n then some n else none
  unless iso.contains `Hpl.Import.isolated do throwError "RtStoreKeyIr: Hpl.Import.isolated is not defined"
  let reads := Hpl.OracleKey.reachFrom env [alone] iso
  let resets := Hpl.OracleKey.reachFrom env iso []
  for n in [`Hpl.Import.importDecl, `Hpl.Import.leanImpl, `Hpl.Import.Layout.of, `Hpl.Import.Layout.decide, `Hpl.Import.Layout.gather, `Hpl.Import.Layout.repAll, `Hpl.Driver.liveFact] do
    unless reads.decls.any (fun d => n.isPrefixOf d.1 || (Name.str n "_at_").isPrefixOf d.1) do throwError "RtStoreKeyIr: {n} is not reached from Import.importAlone"
  unless reads.externs.isEmpty do throwError "RtStoreKeyIr: definitions with no IR reached: {reads.externs.toList}"
  let bad := reads.refs.filter fun n => !resets.refs.contains n && !readOk.any (·.1 == n)
  unless bad.isEmpty do
    throwError "RtStoreKeyIr: a runtime declaration's import (Import.importAlone) reads {bad.toList}, which Import.isolated does not reset and the store's key does not cover"
  IO.println s!"rtstore-key-ir\tdecls={reads.decls.size}\treads={reads.refs.size}\tresets={resets.refs.size}"

open Hpl.Import

def _hpl_reserved : Nat := 1

#eval show CoreM Unit from do
  let env ← getEnv
  let other ← mkEmptyEnvironment
  let alias := mkConst ``Hpl.Var
  let val := mkConst ``Nat
  let src ← RtSource.ofEnv env
  let src := { src with env := runtimeAliases.toEnvExtension.setState src.env ([alias], ({} : PHashMap Expr Expr).insert alias val) }
  let outerIn : ImportIn := { cx := ImportCx.ofEnv {} env, hpl := { `_hpl_outer }, exports := Std.HashMap.insert {} "outer" `outer }
  let outerTables : ImportTables := { facts := { inds := Std.HashMap.insert {} `outer none } }
  let fresh (inp : ImportIn) (t : ImportTables) (n : Name) : CoreM Name := return (← runM inp t n (freshName n)).1
  try
    let owner := rtSourceExt.setState (privateEnvExt.setState env (some other)) (some (some src))
    setEnv owner
    runtimeAliases.insert alias val
    unless (← privateEnv).header.moduleNames.isEmpty do throwError "outer private environment"
    unless (rtSourceExt.getState other).isNone && (privateEnvExt.getState other).isNone do
      throwError "another environment inherited import state"
    let checkOuter : CoreM Unit := do
      unless (← runtimeAliases.find? alias) == some val do throwError "program alias state was lost"
      unless (← privateEnv).header.moduleNames.isEmpty && (rtSourceExt.getState (← getEnv)).isSome &&
             (← fresh outerIn outerTables `_hpl_outer) != `_hpl_outer && outerIn.exports.contains "outer" &&
             outerTables.facts.inds.contains `outer && !outerTables.facts.inds.contains ``Nat do
        throwError "import did not restore program state"
    isolated {} src fun inp t => do
      unless (privateEnvExt.getState (← getEnv)).isNone && (← fresh inp t `_hpl_reserved) != `_hpl_reserved &&
             (← fresh inp t `_hpl_outer) == `_hpl_outer && !inp.exports.contains "outer" &&
             t.facts.inds.isEmpty do throwError "runtime import saw program state"
      unless (← runtimeAliases.find? alias).isNone do throwError "runtime import inherited aliases"
      runtimeAliases.insert alias (mkConst ``Bool)
      return ((), { t with facts := ← Layout.fetch t.facts (.ind ``Nat) })
    checkOuter
    let seen ← IO.mkRef false
    let failed ← try
      isolated {} src fun _ t => do
        unless (← runtimeAliases.find? alias).isNone do throwError "runtime import retained another declaration’s aliases"
        runtimeAliases.insert alias (mkConst ``UInt8)
        seen.set (t.facts.inds[``Nat]?.join.isSome)
        throwError "failed import"
      pure false
    catch _ => pure true
    unless failed && (← seen.get) do throwError "runtime import lost its own facts"
    checkOuter
  finally
    setEnv env

#eval show CoreM Unit from do
  let o : Lean.Options := {}
  let a := (o.set `a "a").set `b "b"
  let some k := rtOptions? a | throwError "key rejected primitive options"
  unless rtOptions? (((o.set `b "b").set `a "a").set `hpl.store "elsewhere" |>.set `hpl.storeCheck true) == some k &&
         rtOptions? (a.set `restore false) != some k && rtOptions? (o.set `a "a\nb=sb") != some k &&
         rtOptions? (a.insert `x (.ofSyntax .missing)) == none do throwError "runtime option key mismatch"
  let e : RtStore.Entry := {
    decl := { name := `f, formals := [{ x := 0, tl := .nat }], ret := .nat, body := .ret 0 }
    exts := #[], prims := #[], paps := #[], inline := false, cold := false, delta := {}, facts := #[] }
  let blob := RtStore.blob k e
  let other := RtStore.blob k { e with inline := true }
  let corrupt := blob.extract 0 8 ++ other.extract 8 other.size
  unless (RtStore.readBlob k blob).isSome && (RtStore.readBlob k other).any (·.inline) &&
         (RtStore.readBlob k corrupt).isNone && (RtStore.readBlob (k.push 0) blob).isNone &&
         (RtStore.readBlob k (blob.extract 0 (blob.size - 1))).isNone do
    throwError "runtime entry integrity mismatch"
