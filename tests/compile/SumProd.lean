import Leaner.Annot.Expect
def digits (s : ByteArray) (i : Nat) (v : UInt64) : Option (UInt64 × Nat) := Id.run do
  let mut v := v
  let mut j := i
  while j < s.size do
    if !(48 ≤ s[j]! && s[j]! ≤ 57) then return some (v, j)
    let d := (s[j]! - 48).toUInt64
    if v > (UInt64.ofNat (2 ^ 64 - 1) - d) / 10 then return none
    v := v * 10 + d
    j := j + 1
  return some (v, j)

def sumNums (s : ByteArray) : UInt64 := Id.run do
  let mut i := 0
  let mut t : UInt64 := 0
  while i < s.size do
    match digits s i 0 with
    | some (v, j) => t := t + v; i := j + 1
    | none => i := i + 1
  return t

partial def next (n : Nat) (perm count : Array Nat) (r : Nat) : Option (Array Nat × Array Nat) :=
  if r == n then none
  else
    let perm := perm.swapIfInBounds 0 r
    match count[r]! with
    | 1 => next n perm (count.set! r (r + 1)) (r + 1)
    | c => some (perm, count.set! r (c - 1))

partial def walk (n : Nat) (perm count : Array Nat) (acc steps : Nat) : Nat × Nat :=
  match next n perm count 1 with
  | some (p, c) => walk n p c (acc + p[0]!) (steps + 1)
  | none => (acc, steps)

structure Parser where
  s : String.Pos.Raw
  str : String

abbrev P := StateT Parser (Except String)

def peek? : P (Option Char) := do let p ← get; return if p.s < p.str.rawEndPos then some (p.s.get p.str) else none
def advance : P Unit := modify fun p => { p with s := p.s.next p.str }

partial def parseDigits (acc : Nat) (n : Nat) : P (Nat × Nat) := do
  match ← peek? with
  | some c => if c.isDigit then advance; parseDigits (acc * 10 + (c.toNat - 48)) (n + 1) else return (acc, n)
  | none => return (acc, n)

partial def parseAll (acc : Nat) : P Nat := do
  match ← peek? with
  | none => return acc
  | some c =>
    if c.isDigit then
      let (v, k) ← parseDigits 0 0
      parseAll (acc + v * k)
    else advance; parseAll acc

def partitionPoint [Inhabited α] (xs : Array α) (p : α → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := xs.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if p xs[mid]! then lo := mid + 1 else hi := mid
  return lo

@[noinline] def keep (s : ByteArray) : List (Option (UInt64 × Nat)) :=
  [digits s 0 0, digits s 3 7, digits s s.size 0]

@[expect allocs hpl "" ≤ 15000,
  c "^static const hpl_cdesc .*\\(void\\*\\)hpl_l_partitionPoint___redArg___lam__0.*___hpl__f[0-9a-f]+,"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 2000
  let text := String.join ((List.range n).map fun k => s!"{k * 7919 % 100000},")
  IO.println (sumNums text.toUTF8)
  IO.println (sumNums "18446744073709551616,12".toUTF8)
  IO.println (walk 7 (Array.range 7) (Array.replicate 7 1 |>.set! 3 4 |>.set! 5 6) 0 0)
  match (parseAll 0).run ⟨0, text.replace "," " "⟩ with
  | .ok (v, _) => IO.println v
  | .error e => IO.println e
  IO.println (repr (keep "123x45".toUTF8))
  let xs := Array.range n
  IO.println ((List.range 50).foldl (fun t k => t + partitionPoint xs (· < k * n / 50)) 0)
