import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, nonblocking, expect decl, refuse "nonblocking.free" "f._hpl#0" at "4" other "*", refuse "nonblocking.free" "f._hpl#3" at "4" other "*"]
def f (xs ys : unique (Array Float32)) (c : Bool) : unique (Array Float32) :=
  if c then xs.set! 0 1.0 else ys.set! 0 2.0
def main : IO Unit := IO.println (f #[1.0] #[2.0] true)
