import Leaner.Annot
import Leaner.Annot.Expect
@[noinline, expect decl]
def app (h : Nat → Array Nat) (i : Nat) : Array Nat := h i
@[noinline, expect decl]
def g (xs : unique (Array Nat)) (i : Nat) : unique (Array Nat) := xs.push i
@[noinline, expect decl, refuse "unique.shared.captured" "f._lam_0@1" at "8:62" other "*"]
def f (xs : Array Nat) (n : Nat) : Array Nat := app (fun i => g xs i) n
