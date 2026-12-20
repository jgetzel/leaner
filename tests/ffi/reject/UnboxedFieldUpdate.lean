import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
inductive Store : Bool → Type 1 where
  | full (xs : Array Ent) : Store true
  | other {α : Type} (xs : Array α) : Store false
@[expect decl,
  refuse "unboxed.convert" "f._hpl:x_8" at "10" says "*`Ent` is @[unboxed]: unbox Array (Ent) (x_2, a field of x_0)*",
  refuse "unboxed.convert" "f._hpl:x_9" at "10" says "*`Ent` is @[unboxed]: box Array (Ent) for a field of a constructor in Lean's layout*"]
def f (s : Store true) (e : Ent) : Store true :=
  match s with
  | .full xs => .full (xs.push e)
