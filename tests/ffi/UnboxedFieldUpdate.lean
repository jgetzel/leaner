import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
inductive Store : Bool → Type where
  | full (xs : Array Ent) : Store true
  | empty : Store false
@[expect decl,
  c "hpl_a[0-9]+_push" in "^f\\._hpl$",
  noc "lean_array_push|hpl_[ast][0-9]+_(unbox|box)" in "^f\\._hpl$",
  c "hpl_t[0-9]+_unbox" in "^f$",
  c "hpl_t[0-9]+_box" in "^f$"]
def f (s : Store true) (e : Ent) : Store true :=
  match s with
  | .full xs => .full (xs.push e)
