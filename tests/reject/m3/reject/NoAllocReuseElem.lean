import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, no_alloc, expect decl, refuse "no_alloc.copy" "r5._hpl#0" at "8:15" other "r5@0"]
def r5 (l : unique (List (Array Float))) : unique (List (Array Float)) :=
  match l with
  | [] => []
  | a :: as => a.set! 0 1.0 :: r5 as
