import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, cold, expect decl] def reload (n : Nat) : Array Float := Array.replicate n 1.0
@[noinline, expect decl] def twice (v k : Float) : Float := if v > 100.0 then v else v * k
@[noinline, no_alloc, expect decl] def f (xs : unique (Array Float)) (k : Float) : Array Float := Id.run do
  if k < 0.0 then return reload xs.size
  let mut xs := xs
  for i in [0:xs.size] do xs := xs.set! i (twice xs[i]! k)
  return xs

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "note\\[no_alloc\\.cold\\]" under "--report",
  hout "note\\[no_alloc\\.checked\\] f@0: `@\\[no_alloc\\]` f:" under "--report",
  hout "it rests on 1 excluded call\\(s\\) of `@\\[cold\\]` functions" under "--report"]
def main : IO Unit := do
  IO.println (f #[1.0, 2.0, 3.0] 2.0)
  IO.println (f #[1.0, 2.0] (-1.0))
