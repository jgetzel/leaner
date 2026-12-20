module

public import Hpl.Back.C

public section

namespace Hpl.Goals
open Lean Hpl

def AlphaSpec : Prop :=
  ∀ (σ : Std.HashMap String String) (fs : List C.Fn) (rt : C.Rt) (heap0 : Array Interp.Cell) (consts0 : Std.HashMap Name Interp.Val)
    (sym : String) (borrowed : List Bool) (args : List Interp.OV) (steps fuel : Nat),
    (∀ a b, σ.getD a a = σ.getD b b → a = b) →
    (∀ x, σ.getD x x ≠ x → ∃ f ∈ fs, x ∈ (f.params ++ f.locals).map (·.2)) →
    let r := C.run fs rt heap0 consts0 sym borrowed args steps fuel
    let r' := C.run (fs.map (C.Fn.alpha σ)) rt heap0 consts0 sym borrowed args steps fuel
    r'.obs = r.obs ∧ ((∃ w, r.result = .error (.unmodelled w)) ↔ (∃ w, r'.result = .error (.unmodelled w)))

end Hpl.Goals
