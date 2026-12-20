import Hpl.Check.OracleKey
import Hpl.Driver.PassCache
open Gear
open Lean

def roots : List Name := [`Hpl.Mid.mid]

def refsOk : List (Name × String) := []

#eval show CoreM Unit from do
  let r := Hpl.OracleKey.reachFrom (← getEnv) roots []
  for n in [`Hpl.Pipeline.runWith, `Hpl.Fuse.program, `Hpl.ParJoin.program, `Hpl.EmitC.Backend.emitUnit] do
    unless r.decls.any (fun d => d.1 == n || (Name.str n "_at_").isPrefixOf d.1) do throwError "PassCacheKeyIr: {n} is not reached"
  if r.decls.any (·.1 == `Hpl.Driver.ownJoinFacts) then
    throwError "PassCacheKeyIr: the passes call Driver.ownJoinFacts themselves: its questions are not recorded (PassCache.Reads)"
  let bad := r.refs.filter fun n => !refsOk.any (·.1 == n)
  unless bad.isEmpty do throwError "PassCacheKeyIr: the pass cache's computation reads {bad.toList}, which its key does not cover"
  IO.println s!"passcache-key-ir\tdecls={r.decls.size}\trefs={r.refs.size}"
