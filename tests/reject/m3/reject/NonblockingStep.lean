import Leaner.Annot
import Leaner.Annot.NoAlloc
import Leaner.Annot.Expect
@[noinline] def integrate (xs : Array Float) : Array Float := xs.map (· + 1.0)
@[noinline, nonblocking, expect decl, refuse "no_alloc.grow" "step@4" at "8:2" other "*"]
def step (xs : unique (Array Float)) (n : Float) : Array Float :=
  let xs := integrate xs
  xs.push n
def main : IO Unit := IO.println (step #[1.0] 2.0).size
