import Leaner.Annot.Expect

def sumTo (lo n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [lo:lo + n] do s := s + i * 1000003 + (i % 7) * i
  return s

def bytes (s : String) (c : Nat) : Nat := Id.run do
  let mut h := c
  for b in s.toUTF8 do h := (h * 31 + b.toNat) % (2 ^ 40)
  return h

def edges (c : Nat) : List Nat :=
  (List.range 8).map fun i => let x := c + i; x * x + (x - 3) - x / 5 + (x <<< 3) + (x >>> 1)

@[expect run, variant "--runtime" "hpl" "-Z" "allow-rt", exec args "3"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 7
  let bases := [2 ^ 20, 2 ^ 30 - 4, 2 ^ 31 - 4, 2 ^ 32 - 4, 2 ^ 40, 2 ^ 62 - 4, 2 ^ 63 - 4, 2 ^ 64 - 4]
  for b in bases do
    let c := b + n - 7
    IO.println s!"{b} bytes {bytes "héllo wörld, usize 32" c}"
    IO.println s!"{b} edges {edges c}"
    IO.println s!"{b} sum {sumTo c (n % 5)}"
