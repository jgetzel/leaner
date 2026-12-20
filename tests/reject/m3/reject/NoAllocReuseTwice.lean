import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.alloc" "r2#3" at "10:4" other "r2@0"]
def r2 (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs =>
    let ys := x :: r2 xs
    x :: ys
