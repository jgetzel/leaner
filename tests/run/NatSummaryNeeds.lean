import Leaner.Annot.Expect

def mx (i c acc : Nat) : Nat :=
  if i < 1 then
    let v := c * 8
    mx (i + 1) c (if acc ≤ v then v else acc)
  else acc
termination_by 1 - i

@[expect run, exec args "3"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 7
  for b in [2305843009213693951, 1099511627776, 4611686018427387900] do
    let c := b + n
    IO.println s!"{b} {mx 0 c 0 - c}"
