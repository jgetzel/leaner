import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def move (xs : unique (Array UInt64)) : unique (Array UInt64) := xs.map (· + 1)
@[noinline, expect decl] def hits (xs : Array UInt64) : Array UInt64 := (xs.map (· % 3)).push 0
@[noinline, expect decl] def damage (xs : Array UInt64) (ds : Array UInt64) : unique (Array UInt64) :=
  (Array.zipWith (fun x d => x - d) xs ds).filter (· > 2)
@[noinline, expect decl] def refill (n : Nat) (xs : unique (Array UInt64)) (s : UInt64) : unique (Array UInt64) × UInt64 := Id.run do
  let mut xs := xs
  let mut s := s
  while xs.size < n do
    xs := xs.push s
    s := s * 5 + 1
  return (xs, s)
@[noinline, expect decl] def step (s : UInt64) (xs : unique (Array UInt64)) : UInt64 × unique (Array UInt64) :=
  let n := xs.size
  let xs := move xs
  let xs := damage xs (hits xs)
  let (xs, s) := refill n xs s
  (s, xs)

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := do
  let mut p := (7, #[1, 2, 3, 4, 5, 6, 7, 8])
  for _ in [0:5] do
    p := step p.1 p.2
  IO.println p
