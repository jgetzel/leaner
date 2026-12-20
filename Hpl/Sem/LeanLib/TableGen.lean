module

public meta import Lean.Elab.Command
public meta import Std.Do.Triple.SpecLemmas
public meta import Hpl.Sem.LeanLib.Kinds
public meta import Lean.Compiler.IR.CompilerM
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.MetaAttr
import Lean.Declaration

public meta section

open Lean Meta Elab Command

namespace Hpl.LeanLib

private def tableRoots : List Name := [`Init, `Std, `Lean]

private def tableCands : MetaM (Array (Name × String)) := do
  let env ← getEnv
  let mut out := #[]
  for (c, ci) in env.constants.map₁.toArray do
    if ci.isUnsafe || ci matches .axiomInfo _ | .thmInfo _ | .inductInfo _ | .recInfo _ | .quotInfo _ then continue
    if isMarkedMeta env c then continue
    let some m := env.getModuleIdxFor? c | continue
    let some mn := env.header.moduleNames[m.toNat]? | continue
    unless tableRoots.any (·.isPrefixOf mn) do continue
    unless (IR.findEnvDecl env c).isSome || (Compiler.getImplementedBy? env c).isSome do continue
    if hasInitAttr env c then continue
    let some (ks, rk) ← (try sigOf ci.type catch _ => pure none) | continue
    unless ks.size > 0 && ks.size ≤ 5 do continue
    out := out.push (c, encSig ks rk)
  return out.qsort fun a b => Name.quickLt a.1 b.1

private def entryTy : Lean.Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``NonScalar))

private def entryExpr (c : Name) (sig : String) : MetaM Lean.Expr := do
  let ci ← getConstInfo c
  let f := mkConst c (ci.levelParams.map fun _ => Level.zero)
  let ty ← inferType f
  let u ← getLevel ty
  let cast := mkApp3 (mkConst ``unsafeCast [u, (Level.succ .zero)]) ty (mkConst ``NonScalar) f
  let inner := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``NonScalar) (toExpr sig) cast
  return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``NonScalar)) (toExpr c) inner

private def addChunk (n : Name) (es : List Lean.Expr) : MetaM Bool := do
  let value ← mkArrayLit entryTy es
  let env ← getEnv
  let type ← mkAppM ``Array #[entryTy]
  try
    addAndCompile (.defnDecl { name := n, levelParams := [], type := type, value := value, hints := .opaque, safety := .unsafe })
    return true
  catch _ =>
    setEnv env
    return false

elab "hpl_prim_table" : command => liftTermElabM do
  let cands ← tableCands
  let mut chunks : Array Name := #[]
  let size := 64
  for i in [0:(cands.size + size - 1) / size] do
    let part := cands.extract (i * size) ((i + 1) * size)
    let es ← part.toList.filterMapM fun (c, s) => try some <$> entryExpr c s catch _ => pure none
    let n := Name.mkStr `Hpl.LeanLib.primChunk s!"c{i}"
    if ← addChunk n es then chunks := chunks.push n
    else
      for (e, j) in es.zipIdx do
        let n := Name.mkStr `Hpl.LeanLib.primChunk s!"c{i}_{j}"
        if ← addChunk n [e] then chunks := chunks.push n
  let arrTy0 ← mkAppM ``Array #[entryTy]
  let arrTy := arrTy0
  let all ← mkArrayLit arrTy (chunks.toList.map (mkConst ·))
  let value ← mkAppM ``Array.flatten #[all]
  addAndCompile (.defnDecl { name := `Hpl.LeanLib.primEntries, levelParams := [], type := arrTy0, value := value, hints := .opaque, safety := .unsafe })

end Hpl.LeanLib
