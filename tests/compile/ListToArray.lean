import Leaner.Annot.Expect
def build : Nat → List UInt64 → List UInt64
  | 0, acc => acc
  | n+1, acc => build n ((n.toUInt64 * 3 + 1) :: acc)

def go (k : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:k] do
    let a := (build (i % 16) []).toArray
    s := s * 31 + a.foldl (· + ·) 0 + a.size.toUInt64
  return s

@[expect run, exec args "300",
  herr "List.toArrayAux._redArg`" under "--explain" × 0,
  hout "." under "--report --only conv-loop" × 0]
def main (args : List String) : IO Unit := do
  let k := (args[0]? >>= String.toNat?).getD 1000
  IO.println s!"{go k}"
