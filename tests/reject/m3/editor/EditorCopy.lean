import Leaner.Annot
import Hpl.Driver.ExplainCmd
@[noinline] def keep (xs : Array Nat) : Nat := (xs.push 0).size
@[noinline] def f (xs : unique (Array Nat)) : unique (Array Nat) :=
  let n := keep xs
  xs.push n
#hpl_explain keep f
