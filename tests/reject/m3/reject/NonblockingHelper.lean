import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline, expect refuse "no_alloc.grow" "g@3" at "5:60" other "*"]
def g (xs : Array Float32) (x : Float32) : Array Float32 := xs.push x
@[noinline, nonblocking, expect decl]
def f (xs : unique (Array Float32)) (x : Float32) : unique (Array Float32) := g (xs.set! 0 x) (x * 2.0)
def main : IO Unit := IO.println (f #[1.5] 2.0).size
