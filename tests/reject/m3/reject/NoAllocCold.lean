import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, cold, expect decl]
def reload (n : Nat) : Array Float := Array.replicate n 0.0
@[noinline, no_alloc, expect decl, refuse "no_alloc.grow" "f._hpl@4" at "8:38" other "*"]
def f (xs : unique (Array Float)) (v : Float) : Array Float :=
  if v < 0.0 then reload xs.size else xs.push v
