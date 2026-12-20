module

public import Hpl.Pass.Unique.Diag

@[expose] public section

namespace Hpl.Unique

open Std

def DiagSpec : Prop :=
  (∀ (o : Origin), sharedId o = .shared o.id.text) ∧
  (∀ (n : Nat) (x : Var) (o : Origin) (why : String) (c : Ctx) (s : S),
    let s' := ((notUnique n x o why).exec c s).2
    s'.diags.size = s.diags.size + 1 ∧ (s'.diags.back?.map (·.id)) = some (sharedId o) ∧ s'.st = s.st) ∧
  (∀ (a b : OriginId), a.text = b.text → a = b)

end Hpl.Unique
