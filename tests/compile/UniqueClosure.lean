import Leaner.Annot
import Leaner.Annot.Expect

@[noinline, expect decl] def bump (xs : unique (Array Nat)) : unique (Array Nat) := xs.push 7

@[noinline, expect decl] def bumpK (k : Nat) (xs : unique (Array Nat)) : unique (Array Nat) := xs.push k

@[noinline] def shared (f : Array Nat → Array Nat) (a : Array Nat) : IO Unit :=
  IO.println s!"{f a} {a}"

@[expect run, flags "-T" "certify",
  c "^x_[0-9]+ = hpl_ensure_exclusive\\(x_[0-9]+\\);$" in "^bump\\._hpl_f[0-9]+$",
  c "^x_[0-9]+ = hpl_ensure_exclusive\\(x_[0-9]+\\);$" in "^bumpK\\._hpl_f[0-9]+$",
  c " restrict x_0" in "^bump$",
  herr "^unique\\tbump\\tparam\\t0\\tensured\\t" under "--explain",
  herr "^unique\\tbumpK\\tparam\\t1\\tensured\\t" under "--explain",
  herr "^unique\\t(bump|bumpK)\\t.*\\tdropped\\t" under "--explain" × 0,
  mutant "" under "-T mutant-unique=ensure",
  mutant "= hpl_ensure_exclusive\\(x_2\\);$" in "^bump\\._hpl_f[0-9]+$" with "= x_2;"]
def main (args : List String) : IO Unit := do
  let n := args.length
  let a := #[1, 2, n]
  let fs : Array (Array Nat → Array Nat) := #[bump, bumpK (n + 3), bumpK 9]
  for i in [0:3] do
    let f := fs[(i + n) % 3]!
    IO.println s!"{f a} {a}"
  let r ← IO.mkRef (bumpK (n + 5))
  let g ← r.get
  IO.println s!"{g a} {a}"
  r.set bump
  let h ← r.get
  IO.println s!"{h a} {a}"
  shared bump a
  shared (bumpK (n + 4)) a
