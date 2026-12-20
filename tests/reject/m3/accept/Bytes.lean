import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (n : UInt8) : unique ByteArray := ((ByteArray.emptyWithCapacity 4).push n).push (n + 1)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := IO.println (f 7).data
