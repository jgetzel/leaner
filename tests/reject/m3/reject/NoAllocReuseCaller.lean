import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl]
def incAll (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs
@[expect decl, refuse "unique.shared.param" "r3@1" at "10:43" other "*"]
def r3 (xs : List UInt64) : List UInt64 := incAll xs
