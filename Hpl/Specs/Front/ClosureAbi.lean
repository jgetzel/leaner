module

public import Hpl.Front.IR.ClosureAbi

@[expose] public section

namespace Hpl

def ClosureAbiSpec : Prop :=
  (∀ n, flatEntryArity n = true ↔ n + 1 ≤ maxClosureArgs) ∧
  closureArityMask + 1 = maxClosureArgs ∧
  (∀ n, n &&& closureArityMask < maxClosureArgs) ∧
  (∀ n, n < maxClosureArgs → n &&& closureArityMask = n) ∧
  (∀ ps r ps' r', flatKey ps r = flatKey ps' r' → ps = ps' ∧ r = r') ∧
  (∀ o : CloOp, (∀ s, o ≠ .call s) → o.ext.params = [{ ty := .obj, borrow := true, erased := false }]) ∧
  (∀ s, (CloOp.call s).ext = flatCallExt s.idx (s.params.map leanOf) s.params s.ret (leanOf s.ret)) ∧
  (∀ s, (CloOp.call s).ext.name = flatCallName s.idx) ∧
  (∀ s, HplOp.place (.clo (.call s)) = some ((CloOp.call s).ext.tvars, (CloOp.call s).ext.lparams, ((CloOp.call s).ext.lret).getD .any)) ∧
  (∀ s, ((CloOp.call s).ext.lret).isSome) ∧
  (∀ t k, (CloOp.test t k).ext.ret = .bool) ∧
  (∀ t k, (∀ s, t ≠ .sig s) → (CloOp.test t k).ext.name = cloIsName t.tested k) ∧
  (∀ s k, (CloOp.test (.sig s) k).ext.name = cloIsName (CloTarget.sig s).tested 0)

end Hpl
