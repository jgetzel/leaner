import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (n : Nat) (c : unique FloatArray) : FloatArray × Float := Id.run do
  let mut c := c
  let mut s := 0.0
  for i in [0:n] do
    c := c.set! i s
    s := s + 1.0
  return (c, s)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  record "unique" "infer" "*" "*" "*x_1:u(0:u,1:u)*" "ret=u(0:u,1:u)*"]
def main : IO Unit := IO.println (f 3 (copy ⟨#[0.0, 0.0, 0.0]⟩)).2
