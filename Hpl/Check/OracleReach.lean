module

public import Lean.Environment
import Hpl.Front.LeanWf
import Hpl.Front.IrFold
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.InitAttr

public section

namespace Hpl.OracleKey
open Lean

private def roots : List Name := [`Hpl.Oracle.oracle, `Hpl.Oracle.run, `Hpl.Oracle.rtPrims, `Hpl.Oracle.rtRawPrims, `Hpl.libTable]
private def cut : List Name := [`Hpl.Oracle.snapshots, `Hpl.Oracle.reference, `Hpl.Oracle.caseInputs, `Hpl.Oracle.dumpStages]

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

structure Reach where
  decls : Array (Name × String) := #[]
  refs : Array Name := #[]
  externs : Array Name := #[]

def reachFrom (env : Environment) (roots cut : List Name) : Reach := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toArray
  let mut r : Reach := {}
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if seen.contains f || cut.contains f || !(`Hpl).isPrefixOf (modOf env f) then continue
    seen := seen.insert f
    if hasInitAttr env f then
      r := { r with refs := r.refs.push f }
      continue
    match IR.findEnvDecl env f with
    | some d@(.fdecl (body := b) ..) =>
      r := { r with decls := r.decls.push (f, toString d) }
      todo := todo ++ FnBody.callees b
    | _ => r := { r with externs := r.externs.push f }
  return r

def reach (env : Environment) : Reach := reachFrom env roots cut

end Hpl.OracleKey
