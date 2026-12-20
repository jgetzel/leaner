import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, nonblocking, expect decl, refuse "nonblocking.count" "f._hpl#0" at "3" other "*", refuse "nonblocking.count" "f._hpl#1" at "3" other "*"]
def f (xs ys : Array Float32) : Array Float32 := if xs.size > 0 then xs else ys
def main : IO Unit := IO.println (f #[1.0] #[2.0])
