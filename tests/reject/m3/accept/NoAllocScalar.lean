import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, no_alloc, expect decl] def f (xs : unique ByteArray) (a b : UInt8) : unique ByteArray := xs.set! 0 (a * b + 1)

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f (copy ⟨#[0, 0]⟩) 3 4).data
