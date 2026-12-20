import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (a : @& Array Nat) (xs : unique (Array Nat)) : unique (Array Nat) := xs.push a.size

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "\"fn\":\"f\",.*\"record\":\"var\",.*\"state\":\"borrowed\",\"var\":\"x_0\"" under "--explain --json",
  hout "\"fn\":\"f\",.*\"record\":\"var\",.*\"state\":\"unique\",\"var\":\"x_1\"" under "--explain --json"]
def main : IO Unit := IO.println (f #[1, 2] #[])
