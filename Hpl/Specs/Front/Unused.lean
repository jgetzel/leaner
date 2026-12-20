module

public import Hpl.Front.CodeKit
public import Hpl.Pass.Layout

@[expose] public section

namespace Hpl

inductive Unused.Laid (adts : Std.HashMap Ty.Key AdtInfo) : Ty → Unused → Prop
  | lit {t : Ty} {l : Lit} : Layout.litOk adts t l = true → (l matches .bool _ | .int .. | .f64 _ | .f32 _ | .erased) = true →
      Unused.Laid adts t (.lit l)
  | mk {k : Ty.Key} {r : Rec} {fs : List (Ty × Unused)} : fs.map (·.1) = r.fields.map (·.2) → (∀ p ∈ fs, Unused.Laid adts p.1 p.2) →
      Unused.Laid adts (.struct k r) (.mk fs)
  | vmk {n : Ty.Key} {a : AdtInfo} {c : Nat} {fs : List (Ty × Unused)} : adts[n]? = some a → a.vals[c]? = some (fs.map (·.1)) →
      (∀ p ∈ fs, Unused.Laid adts p.1 p.2) → Unused.Laid adts (.sum n) (.vmk c fs)

def UnusedSpec : Prop :=
  ∀ adts fuel t u, Ty.unused adts fuel t = some u → Unused.Laid adts t u

end Hpl
