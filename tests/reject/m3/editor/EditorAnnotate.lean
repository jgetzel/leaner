import Leaner.Annot
import Hpl.Driver.ExplainCmd
@[noinline] def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline] def f (xs : Array Nat) : unique (Array Nat) := g xs
#hpl_explain g f
