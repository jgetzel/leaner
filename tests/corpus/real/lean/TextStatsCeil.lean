def P : Nat := 1000000007

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def mkWord (s : UInt64) : String :=
  String.ofList <| (List.range ((s >>> 33).toNat % 3 + 1)).map fun i =>
    Char.ofNat (97 + ((s >>> (UInt64.ofNat (8 * i + 40))).toNat % 4))

def genWords (n : Nat) : List String :=
  go n 0x9E3779B97F4A7C15 []
where
  go : Nat → UInt64 → List String → List String
    | 0, _, acc => acc
    | k + 1, s, acc => let s' := lcg s; go k s' (mkWord s' :: acc)

def strHash (w : String) : Nat := w.toList.foldl (fun h c => (h * 31 + c.toNat) % P) 7

inductive AL where
  | nil
  | cons (k : String) (c : Nat) (tail : AL)

def bump (w : String) : AL → AL
  | .nil => .cons w 1 .nil
  | .cons v c rest => if v == w then .cons v (c + 1) rest else .cons v c (bump w rest)

def before (ak : String) (ac : Nat) (bk : String) (bc : Nat) : Bool := ac > bc || (ac == bc && ak < bk)

def insertSorted (k : String) (c : Nat) : AL → AL
  | .nil => .cons k c .nil
  | .cons xk xc xs => if before k c xk xc then .cons k c (.cons xk xc xs) else .cons xk xc (insertSorted k c xs)

def isort : AL → AL
  | .nil => .nil
  | .cons k c rest => insertSorted k c (isort rest)

def AL.length : AL → Nat → Nat
  | .nil, n => n
  | .cons _ _ t, n => t.length (n + 1)

def topHash : AL → Nat → Nat → Nat
  | .cons w c t, k + 1, h => topHash t k ((h * 131 + strHash w * 7 + c) % P)
  | _, _, h => h

def longest (ws : List String) : String :=
  ws.foldr (fun w best => if w.length > best.length then w else best) ""

def total : List String → Nat → Nat
  | [], t => t
  | w :: ws, t => total ws (t + w.length)

def ascGo (a : String) : List String → Nat → Nat
  | [], k => k
  | b :: rest, k => ascGo b rest (if a < b then k + 1 else k)

def ascending : List String → Nat
  | [] => 0
  | a :: rest => ascGo a rest 0

def run (n : Nat) : Nat × Nat :=
  let words := genWords n
  let freq := words.foldl (fun m w => bump w m) AL.nil
  let cs := (total words 0 * 1000003 + topHash (isort freq) 5 0 + ascending words * 17 + strHash (longest words)) % P
  (cs, freq.length 0)

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 20000
  let (cs, distinct) := run n
  IO.println s!"{cs} {distinct}"
  return 0
