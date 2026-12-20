import Leaner.Annot
import Leaner.Annot.Expect

@[noinline, expect decl] def copyDigits (digits : String) : String := copy digits

@[expect run, flags "--runtime" "lean",
  cmd "bash" "-c" "leanc -O1 -DHPL_C=\\\"{dir}/hpl.c\\\" tests/compile/ensure_mpz.c -o {dir}/ensure_mpz && [ \"$({dir}/ensure_mpz)\" = ok ]"]
def main (args : List String) : IO Unit := do
  let digits := args.headD "123456789012345678901234567890"
  let r := copyDigits digits
  IO.println s!"{digits} {r}"
