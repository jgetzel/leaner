import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (xs : unique (Array Nat)) (n : Nat) : unique (Array Nat) := Id.run do
  let mut ys := xs
  for i in [0:n] do
    ys := ys.push i
  return ys

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "\"fn\":\"f\",.*\"record\":\"var\",.*\"state\":\"unique\",\"var\":\"x_0\"" under "--explain --json",
  hout "\"fn\":\"f\",.*\"record\":\"var\",.*\"state\":\"shared\",\"var\":\"x_1\"" under "--explain --json",
  record "unique" "infer" "*" "*" "*params=x_0:-,x_1:u*" "ret=u*"]
def main : IO Unit := IO.println (f #[] 3)
