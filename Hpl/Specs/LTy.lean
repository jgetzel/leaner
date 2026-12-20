module

public import Hpl.Front.IR

public section

set_option autoImplicit false

namespace Hpl.Place

mutual
def LTy.betaSafe (σ : List LTy) (c : Nat) : LTy → Prop
  | .var i bs => (c ≤ i → ∃ s, σ[i - c]? = some s ∧ (bs = [] ∨ ∀ k b, s ≠ .lam k b)) ∧ LTy.betaSafes σ c bs
  | .data _ bs => LTy.betaSafes σ c bs
  | .array e => LTy.betaSafe σ c e
  | .fn ps r => LTy.betaSafes σ c ps ∧ LTy.betaSafe σ c r
  | .lam k b => LTy.betaSafe σ (c + k) b
  | .scalar | .leaf | .any | .never => True
def LTy.betaSafes (σ : List LTy) (c : Nat) : List LTy → Prop
  | [] => True
  | t :: ts => LTy.betaSafe σ c t ∧ LTy.betaSafes σ c ts
end

end Hpl.Place
