import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.box" "r1#0" at "4" other "r1@0", refuse "no_alloc.alloc" "r1#1" at "7:10" other "r1@0", refuse "no_alloc.box" "r1#4" at "4" other "r1@0"]
def r1 (n : UInt64) (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => [n]
  | x :: xs => (x + n) :: r1 n xs
