import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, nonblocking, expect decl, refuse "nonblocking.alloc" "f#0" at "3" other "*", refuse "nonblocking.alloc" "f#1" at "3" other "*"]
def f (x : Float32) (l : List Float32) : List Float32 := x :: l
def main : IO Unit := IO.println (f 1.5 [])
