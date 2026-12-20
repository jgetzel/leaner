import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def take (p : unique (Array Nat) × unique (Array Nat)) : unique (Array Nat) := p.1.push p.2.size

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "\"fn\":\"take\",.*\"record\":\"var\",.*\"state\":\"unique\",\"var\":\"x_0\"" under "--explain --json",
  hout "\"fn\":\"take\",.*\"record\":\"var\",.*\"state\":\"borrowed\",\"var\":\"x_1\"" under "--explain --json"]
def main : IO Unit := IO.println (take (#[1], #[2, 3]))
