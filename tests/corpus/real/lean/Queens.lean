def P : Nat := 1000000007

def safe (qs : List Nat) (c : Nat) : Bool :=
  (qs.zip (List.range qs.length)).all fun (q, i) => q != c && q + (i + 1) != c && c + (i + 1) != q

def extend (n : Nat) (sols : List (List Nat)) : List (List Nat) :=
  sols.flatMap fun qs => ((List.range n).filter (safe qs)).map (· :: qs)

def queens (n : Nat) : List (List Nat) := (List.range n).foldl (fun sols _ => extend n sols) [[]]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 8
  let sols := queens n
  let cs := sols.foldl (fun h qs => (h * 31 + qs.foldl (fun g q => (g * 7 + q) % P) 0) % P) 0
  IO.println s!"{cs} {sols.length}"
  return 0
