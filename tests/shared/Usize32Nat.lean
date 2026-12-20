def sumTo (lo n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [lo:lo + n] do s := s + i * 1000003 + (i % 7) * i
  return s

def climb (x k : Nat) : Nat := Id.run do
  let mut a := x
  for _ in [0:k] do a := a * 3 + 1
  return a

def weigh (xs : Array Nat) (c : Nat) : Nat := Id.run do
  let mut acc := 0
  let mut i := 0
  while i < xs.size do
    acc := acc + xs[i]! * (c + i) - (if i % 3 == 0 then c else 0)
    i := i + 1
  return acc

def bytes (s : String) (c : Nat) : Nat := Id.run do
  let mut h := c
  for b in s.toUTF8 do h := (h * 31 + b.toNat) % (2 ^ 40)
  return h

def edges (c : Nat) : List Nat :=
  (List.range 8).map fun i => let x := c + i; x * x + (x - 3) - x / 5 + (x <<< 3) + (x >>> 1)

def cmps (c : Nat) : List Bool :=
  let a := c + 2
  [a < c + 3, a ≤ c + 1, a == c + 2, c < a, (a - 3) < c, a * 2 < c * 2 + 5, a.toUSize.toNat == a, (a * a).toUInt64.toNat == a * a % 2 ^ 64]

def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let bases := [2 ^ 20, 2 ^ 30 - 4, 2 ^ 31 - 4, 2 ^ 32 - 4, 2 ^ 40, 2 ^ 62 - 4, 2 ^ 63 - 4, 2 ^ 64 - 4]
  for b in bases do
    let c := b + n - 7
    IO.println s!"{b} sum {sumTo c (n + 3)} climb {climb c 3} {climb (c % 1000) 25}\n{b} weigh {weigh ((Array.range (n + 4)).map (· + c)) c} {weigh #[c, c + 1, c + 2] 5}\n{b} bytes {bytes "héllo wörld, usize 32" c} edges {edges c} cmps {cmps c}"
