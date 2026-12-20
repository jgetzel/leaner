import Leaner.Annot.Expect

@[expect emitted]
def gen (n : Nat) : List Nat :=
  go n 7 []
where
  @[expect emitted]
  go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | k + 1, s, acc => let s' := (s * 1103515245 + 12345) % 2147483648; go k s' (s' % 10 :: acc)

@[expect emitted, explain "csimp" "logical"]
def run (n : Nat) : Nat × Nat × Nat :=
  let ws := gen n
  let top := (ws.take 5).foldl (· + ·) 0
  let asc := ((ws.zip ws.tail).filter fun (a, b) => a < b).length
  (top, asc, ws.length)

@[expect run]
def main (args : List String) : IO Unit := do
  let k := (args.head? >>= String.toNat?).getD 0
  for n in [0, 1, 2, 5, 6, 1000 + k] do
    let (t, a, l) := run n
    IO.println s!"{n} {t} {a} {l}"
