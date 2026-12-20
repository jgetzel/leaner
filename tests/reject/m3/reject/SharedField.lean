import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline, expect decl, refuse "unique.shared.field" "f@5" at "6:95" other "*"]
def f (xss : unique (Array (Array Nat))) : unique (Array Nat) × unique (Array (Array Nat)) := (g xss[0]!, xss.pop)
