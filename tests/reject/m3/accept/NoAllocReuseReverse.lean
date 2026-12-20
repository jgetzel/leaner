import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, no_alloc, expect decl] def r6 (l : unique (List UInt64)) : List UInt64 :=
  match l with
  | [] => []
  | x :: xs => x :: xs.reverse

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "reuse=unique" under "--report"]
def main : IO Unit := IO.println s!"{r6 [1, 2, 3, 4]} {r6 []}"
