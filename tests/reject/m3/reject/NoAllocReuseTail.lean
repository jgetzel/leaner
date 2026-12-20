import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl]
def incAll (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs
@[noinline, no_alloc, expect decl, refuse "unique.used-after-consume" "r4@7" at "13:21" other "*"]
def r4 (l : unique (List UInt64)) : unique (List UInt64) × Nat :=
  match l with
  | [] => ([], 0)
  | x :: xs => (x :: incAll xs, xs.length)
