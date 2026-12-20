import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.box" "r0#3" at "4" other "r0@0", refuse "no_alloc.alloc" "r0#4" at "9:4" other "r0@0"]
def r0 (l : List UInt64) : List UInt64 :=
  match l with
  | [] => []
  | x :: xs =>
    (x + 1) :: r0 xs
