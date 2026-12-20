module

public import Hpl.Front.IR.Decl
public import Lean.Compiler.LCNF.Basic
import Hpl.Front.Import.Ty

public section

namespace Hpl.Import

open Lean Compiler.LCNF

def discriminantShape? (ctors : Array CtorInfo) : Option ShapeFact :=
  match ctors.toList.partition (·.isRef) with
  | ([cell], sc :: rest) => some (.oneCell cell.cidx sc.cidx (rest.length + 1))
  | (_ :: _, []) => some .noScalar
  | _ => none

def abiSignature (f : Name) (sig : Signature .impure) : Except String (List (Option ExtParam) × Ty) := do
  unless sig.name == f do throw s!"expected ABI of `{f}`, got `{sig.name}`"
  let ps ← sig.params.toList.mapM fun p => do
    if p.type == ImpureType.void then return none
    let some ty := ofImpure? p.type | throw s!"`{f}` has a parameter of impure type `{p.type}`"
    return some { ty, borrow := p.borrow, erased := p.type == ImpureType.erased : ExtParam }
  let some ret := ofImpureResult? sig.type | throw s!"`{f}` has result type `{sig.type}` in Lean's ABI"
  return (ps, ret)

def unlikelyFn (f : Name) (decl? : Option (Compiler.LCNF.Decl .pure)) (ps : List (Option ExtParam))
    (ret : Ty) : Except String ExtFn := do
  let ident := decl?.any fun d => d.name == f && match d.params, d.value with
    | #[p], .code (.return y) => y == p.fvarId
    | _, _ => false
  unless ident && ret.isScalar && ps.length == 1 && ps.all (·.any (fun p => !p.erased && p.ty == ret)) do
    throw s!"`@[unlikely]` `{f}` is not the identity on a scalar (its body is not its one parameter): hpl emits a call of it as its argument"
  return { name := f, kind := .inline "#1", params := ps.filterMap id, ret, unlikely := true }

end Hpl.Import
