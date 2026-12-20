import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def p {α} (xs : unique (Array α)) (v : α) : unique (Array α) := xs.push v
@[noinline, expect decl] def q (xs : unique (Array String)) : unique (Array String) := p (p xs "a") "b"

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (q #[])
