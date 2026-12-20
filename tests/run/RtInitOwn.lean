import tests.run.RtInitOwnA
import tests.run.RtInitOwnM

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 20
  let m := mkTable n
  counter.modify (· + 1)
  IO.println s!"{m.size} {m.getD 3 "?"} {(m.get? (n-1)).getD "-"} {countBig m} {← counter.get} {scaled (n * 7)}"
