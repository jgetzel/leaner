import Leaner.Annot
import Hpl.Driver.ExplainCmd
@[noinline] def sumAll (xs : @& Array Nat) (k : Nat) : Nat := xs.foldl (· + ·) k
@[noinline] def grow (ys : unique (Array Nat)) (n : Nat) : unique (Array Nat) := ys.push n
#hpl_explain sumAll grow
