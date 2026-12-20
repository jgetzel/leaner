import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def mat (n : Nat) (c : unique FloatArray) : unique FloatArray := Id.run do
  let mut c := c
  for i in [0:n] do
    for j in [0:n] do
      c := c.set! (i * n + j) (Float.ofNat (i + j))
  return c

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  record "unique" "infer" "*" "*" "*x_3:u*" "ret=u*"]
def main : IO Unit := IO.println (mat 2 (copy ⟨#[0.0, 0.0, 0.0, 0.0]⟩)).data
