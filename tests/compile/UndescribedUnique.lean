import Leaner.Annot
import Leaner.Annot.Expect

inductive V : Nat → Type where
  | nil : V 0
  | cons : Nat → V n → V (n + 1)

def V.sum : V n → Nat
  | .nil => 0
  | .cons a r => a + r.sum

@[noinline, expect decl,
  herr "^tests/compile/UndescribedUnique\\.lean:[0-9]+: warning\\[annot\\.undescribed\\] bump:x_[0-9]+: `unique` on parameter `v` of bump is not used.*task #2583" under "--decl bump",
  herr "^tests/compile/UndescribedUnique\\.lean:[0-9]+: error\\[annot\\.undescribed\\] bump:x_[0-9]+: " under "--decl bump --strict" fails,
  herr "annot\\.undescribed" under "--decl plain" × 0]
def bump (v : unique (V n)) : V (n + 1) := .cons 1 v

@[noinline, expect decl] def plain (v : V n) : V (n + 1) := .cons 2 v

@[expect run] def main (args : List String) : IO Unit :=
  IO.println s!"{(bump (V.cons args.length (V.cons 2 .nil))).sum} {(plain (V.cons 1 .nil)).sum}"
