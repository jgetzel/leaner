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

def bump (w : String) : List (String × Nat) → List (String × Nat)
  | [] => [(w, 1)]
  | (v, c) :: rest => if v == w then (v, c + 1) :: rest else (v, c) :: bump w rest

def before (a b : String × Nat) : Bool := a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

def insertSorted (e : String × Nat) : List (String × Nat) → List (String × Nat)
  | [] => [e]
  | x :: xs => if before e x then e :: x :: xs else x :: insertSorted e xs

def isort (l : List (String × Nat)) : List (String × Nat) := l.foldr insertSorted []

def longest (ws : List String) : String :=
  ws.foldr (fun w best => if w.length > best.length then w else best) ""

def run (n : Nat) : Nat × Nat :=
  let words := genWords n
  let total := (words.map String.length).foldl (· + ·) 0
  let freq := words.foldl (fun m w => bump w m) []
  let top := (isort freq).take 5
  let topHash := top.foldl (fun h (w, c) => (h * 131 + strHash w * 7 + c) % P) 0
  let ascending := ((words.zip words.tail).filter fun (a, b) => a < b).length
  let cs := (total * 1000003 + topHash + ascending * 17 + strHash (longest words)) % P
  (cs, freq.length)

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 20000
  let (cs, distinct) := run n
  IO.println s!"{cs} {distinct}"
  return 0
