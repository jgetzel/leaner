inductive Tree where
  | leaf
  | node (l r : Tree) (item : UInt64)

def make (i : UInt64) : Nat → Tree
  | 0 => .node .leaf .leaf i
  | d + 1 => .node (make (2 * i) d) (make (2 * i + 1) d) i

def check : Tree → UInt64
  | .leaf => 0
  | .node l r i => 1 + i + check l + check r

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 16
  let t0 ← IO.monoNanosNow
  let long := make 1 n
  let mut total : UInt64 := 0
  let mut d := 4
  while d ≤ n do
    let iters := 1 <<< (n - d + 4)
    for _ in [0:iters] do
      total := total + check (make 1 d)
    d := d + 4
  total := total + check long
  let t1 ← IO.monoNanosNow
  IO.println s!"{total} {t1 - t0}"
  return 0
