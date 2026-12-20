def P : Nat := 1000000007

def safeGo (c : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | q :: qs, i => if q == c then false else if q + (i + 1) == c then false else if c + (i + 1) == q then false else safeGo c qs (i + 1)

def rows (qs : List Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, tl => tl
  | c + 1, tl => rows qs c (if safeGo c qs 0 then (c :: qs) :: tl else tl)

def extend (n : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | qs :: rest => rows qs n (extend n rest)

def queens (n : Nat) : List (List Nat) := (List.range n).foldl (fun sols _ => extend n sols) [[]]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 8
  let sols := queens n
  let cs := sols.foldl (fun h qs => (h * 31 + qs.foldl (fun g q => (g * 7 + q) % P) 0) % P) 0
  IO.println s!"{cs} {sols.length}"
  return 0
