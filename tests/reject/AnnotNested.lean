import Leaner.Annot
import Leaner.Annot.Expect

@[noinline, expect fail "error\\[annot\\.nested\\].*fix: "]
def bad (xs : Array (unique (Array Nat))) : Nat := xs.size
