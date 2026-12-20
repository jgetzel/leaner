import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def incAll (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs
@[expect decl, refuse "unique.shared.param" "g@4" at "9:49" other "*"]
def g (xs : List UInt64) : List UInt64 × Nat := (incAll (0 :: xs), xs.length)
