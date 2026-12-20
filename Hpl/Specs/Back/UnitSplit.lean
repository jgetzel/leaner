module

public import Hpl.Back.EmitC.Program

public section

namespace Hpl.Goals
open Lean Hpl

def UnitSplitSpec : Prop :=
  ∀ (symOf : Name → Except String String) (imported : Name → Bool) (p : Program) (e : EmitC.EmitIn) (modSfx : String)
    (unref : Name → Name) (bignum bnGmp : Bool) (u : C.CUnit) (r : Array (ByteArray × ByteArray) × Nat × ByteArray × Nat),
    EmitC.emitUnit symOf imported p e none modSfx unref bignum bnGmp = .ok (u, r) →
      EmitC.cItems symOf p e = .ok (u.decls.toList.flatMap (·.all)) ∧
      (∀ o ∈ u.decls.toList, ∀ f ∈ o.fns, ∀ g ∈ C.Stmt.callsList f.body,
        (∃ o' ∈ u.decls.toList, ∃ f' ∈ o'.fns, f'.sym = g) ∨ g ∈ u.glueSyms ∨ g ∈ u.externSyms) ∧
      ∀ o ∈ u.prims.toList, ∀ f ∈ o.fns, ∀ o' ∈ u.decls.toList, ∀ f' ∈ o'.fns, f.sym ≠ f'.sym ∧ f.sym ∉ C.Stmt.callsList f'.body

end Hpl.Goals
