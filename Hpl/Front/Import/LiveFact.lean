module

public import Lean.Environment
public import Hpl.Front.IR.Decl
import Hpl.Front.TotalNs
import Hpl.Front.IrFold
import Hpl.Front.Import.Clone
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.PhaseExt

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

private def divHere (env : Environment) (f : Name) : Bool :=
  match env.find? f with
    | some (.opaqueInfo _) => true
    | some ci => ci.isUnsafe && !((privateToUserName f).getRoot ∈ [`Array, `ByteArray, `FloatArray]
        && ((env.getModuleIdxFor? f).bind (env.header.moduleNames[·]?)).any (·.getRoot == `Init))
    | none => false

private def mayDiverge (env : Environment) (f : Name) : Bool :=
  divHere env f || match f with
    | .anonymous => false
    | .str p _ | .num p _ => mayDiverge env p

private def irCalls : IR.FnBody → Option (Array Name) :=
  FnBody.foldPost (fun acc b => acc.bind fun cs => match b with
    | .vdecl _ _ (.fap f _) _ => some (cs.push f)
    | .vdecl _ _ (.ap ..) _ | .vdecl _ _ (.pap ..) _ | .unreachable => none
    | _ => some cs) (some #[])

private def dataNs : List String := Fuse.totalNs ++ ["Int", "Char", "String", "Array", "ByteArray", "FloatArray", "System.Platform"]

def irTotal (env : Environment) (n : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[n]
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    if seen.size > 4096 || f.toString.contains "panic" then return false
    match IR.findEnvDecl env f with
    | some (.fdecl (body := b) ..) =>
      if mayDiverge env f then return false
      let some cs := irCalls b | return false
      todo := todo ++ cs
    | some (.extern ..) =>
      let ok := match f with | .str p s => dataNs.contains p.toString && !s.contains '!' | _ => false
      unless ok do return false
    | none => return false
  return true

def hasNoInline (env : Environment) (n : Name) : Bool :=
  Compiler.hasNoInlineAttribute env n || (getDeclCore? env monoExt n).any (·.noinlineAttr)

def liveFactWith (env : Environment) (n : Name) (noinline : Bool) : PassCache.NameFact :=
  let noPanic := irTotal env n
  { div := divHere env n, noinline, present := env.contains n, noPanic
    total := (IR.findEnvDecl env n matches some (.fdecl ..) || Fuse.inTotalNs n) && noPanic
    noEffect := Import.pureFn env n, init := hasInitAttr env n }

def liveFact (env : Environment) (n : Name) : PassCache.NameFact :=
  liveFactWith env n (hasNoInline env n)

end Hpl.Driver
