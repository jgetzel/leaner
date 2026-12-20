import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] partial def row (c : unique FloatArray) (a b : @& FloatArray) (n i j k : Nat) (s : Float) : unique FloatArray :=
  if k < n then row c a b n i j (k + 1) (s + a[i * n + k]! * b[k * n + j]!) else c.set! (i * n + j) s
@[noinline, expect decl] partial def matmul (c : unique FloatArray) (a b : @& FloatArray) (n i j : Nat) : unique FloatArray :=
  if i < n then
    if j < n then matmul (row c a b n i j 0 0.0) a b n i (j + 1) else matmul c a b n (i + 1) 0
  else c

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := do
  let a : FloatArray := ⟨#[1.0, 2.0, 3.0, 4.0]⟩
  IO.println (matmul (copy ⟨#[0.0, 0.0, 0.0, 0.0]⟩) a a 2 0 0).data
