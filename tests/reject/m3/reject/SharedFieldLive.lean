import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def g (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 1
@[noinline, expect decl]
def h (p : @& Array Nat × Nat) : Nat := p.2
@[noinline, expect decl, refuse "unique.shared.field" "f@4" at "9:11" other "*"]
def f (p : unique (Array Nat) × Nat) : unique (Array Nat) × Nat :=
  let a := g p.1
  (a, h p)
