inductive Re where
  | empty
  | eps
  | chr (c : Char)
  | any
  | cls (neg : Bool) (ranges : List (Char × Char))
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
deriving Inhabited, BEq, Repr

namespace Re

def mkSeq : Re → Re → Re
  | empty, _ => empty
  | _, empty => empty
  | eps, r => r
  | r, eps => r
  | a, b => seq a b

def rank : Re → Nat
  | empty => 0 | eps => 1 | chr _ => 2 | any => 3 | cls .. => 4 | seq .. => 5 | alt .. => 6 | star _ => 7

def cmp : Re → Re → Ordering
  | chr a, chr b => compare a b
  | a, b => compare (rank a) (rank b)

def mkAlt : Re → Re → Re
  | empty, r => r
  | r, empty => r
  | a, b =>
    if a == b then a
    else match a, b with
      | alt x y, b => if y == b then a else if x == b then a else alt a b
      | _, _ => if cmp a b == .gt then alt b a else alt a b

def mkStar : Re → Re
  | star r => star r
  | eps => eps
  | empty => eps
  | r => star r

def inClass (neg : Bool) (ranges : List (Char × Char)) (c : Char) : Bool :=
  let hit := ranges.any fun (lo, hi) => lo ≤ c && c ≤ hi
  hit != neg

def nullable : Re → Bool
  | empty | chr _ | any | cls .. => false
  | eps | star _ => true
  | seq a b => nullable a && nullable b
  | alt a b => nullable a || nullable b

def deriv (c : Char) : Re → Re
  | empty | eps => empty
  | chr d => if c == d then eps else empty
  | any => eps
  | cls neg rs => if inClass neg rs c then eps else empty
  | seq a b =>
    let d := mkSeq (deriv c a) b
    if nullable a then mkAlt d (deriv c b) else d
  | alt a b => mkAlt (deriv c a) (deriv c b)
  | star a => mkSeq (deriv c a) (star a)

def matchesFull (r : Re) (s : String) : Bool :=
  nullable (s.foldl (fun r c => deriv c r) r)

def longestAt (r : Re) (s : String) (i : String.Pos.Raw) : Option Nat :=
  let rec go (r : Re) (p : String.Pos.Raw) (n : Nat) (best : Option Nat) (fuel : Nat) : Option Nat :=
    let best := if nullable r then some n else best
    match fuel with
    | 0 => best
    | fuel + 1 =>
      if p.atEnd s || r == empty then best
      else go (deriv (p.get s) r) (p.next s) (n + 1) best fuel
  go r i 0 none s.length

def findAll (r : Re) (s : String) : List (Nat × Nat) :=
  let rec go (p : String.Pos.Raw) (idx : Nat) (acc : List (Nat × Nat)) (fuel : Nat) : List (Nat × Nat) :=
    match fuel with
    | 0 => acc.reverse
    | fuel + 1 =>
      if p.atEnd s then acc.reverse
      else match longestAt r s p with
        | some n => if n == 0 then go (p.next s) (idx + 1) acc fuel
                    else go (advanceBy s n p) (idx + n) ((idx, n) :: acc) fuel
        | none => go (p.next s) (idx + 1) acc fuel
  go 0 0 [] (s.length + 1)
where
  advanceBy (s : String) (n : Nat) (p : String.Pos.Raw) : String.Pos.Raw :=
    (List.range n).foldl (fun p _ => p.next s) p

structure St where
  cs : Array Char
  i : Nat

abbrev P := StateT St (Except String)

def peek : P (Option Char) := do
  let s ← get
  return s.cs[s.i]?

def bump : P Unit := modify fun s => { s with i := s.i + 1 }

def fail {α} (m : String) : P α := do throw s!"regex: {m} at {(← get).i}"

def parseClass : P Re := do
  let neg ← do
    if (← peek) == some '^' then bump; pure true else pure false
  let rec loop (acc : List (Char × Char)) (fuel : Nat) : P (List (Char × Char)) := do
    match fuel with
    | 0 => fail "class too long"
    | fuel + 1 =>
    match ← peek with
    | none => fail "unterminated class"
    | some ']' => bump; return acc.reverse
    | some lo =>
      bump
      let s ← get
      if s.cs[s.i]? == some '-' && s.cs[s.i + 1]? != some ']' && s.cs[s.i + 1]?.isSome then
        let hi := s.cs[s.i + 1]!
        modify fun s => { s with i := s.i + 2 }
        loop ((lo, hi) :: acc) fuel
      else loop ((lo, lo) :: acc) fuel
  let rs ← loop [] 256
  return .cls neg rs

mutual
  partial def parseAlt : P Re := do
    let a ← parseSeq
    if (← peek) == some '|' then
      bump
      let b ← parseAlt
      return mkAlt a b
    else return a

  partial def parseSeq : P Re := do
    match ← peek with
    | none | some '|' | some ')' => return .eps
    | _ =>
      let a ← parseRep
      let b ← parseSeq
      return mkSeq a b

  partial def parseRep : P Re := do
    let a ← parseAtom
    parsePost a

  partial def parsePost (a : Re) : P Re := do
    match ← peek with
    | some '*' => bump; parsePost (mkStar a)
    | some '+' => bump; parsePost (mkSeq a (mkStar a))
    | some '?' => bump; parsePost (mkAlt .eps a)
    | _ => return a

  partial def parseAtom : P Re := do
    match ← peek with
    | none => fail "unexpected end"
    | some '(' =>
      bump
      let r ← parseAlt
      if (← peek) != some ')' then fail "expected ')'"
      bump
      return r
    | some '[' => bump; parseClass
    | some '.' => bump; return .any
    | some '\\' =>
      bump
      match ← peek with
      | some 'd' => bump; return .cls false [('0', '9')]
      | some 'w' => bump; return .cls false [('a', 'z'), ('A', 'Z'), ('0', '9'), ('_', '_')]
      | some 's' => bump; return .cls false [(' ', ' '), ('\t', '\t'), ('\n', '\n')]
      | some c => bump; return .chr c
      | none => fail "dangling backslash"
    | some c =>
      if c == '*' || c == '+' || c == '?' then fail s!"nothing to repeat '{c}'"
      bump; return .chr c
end

def parse (src : String) : Except String Re :=
  match (do let r ← parseAlt; if (← peek).isSome then fail "unbalanced ')'" else pure r : P Re).run ⟨src.toList.toArray, 0⟩ with
  | .ok (r, _) => .ok r
  | .error e => .error e

def size : Re → Nat
  | seq a b | alt a b => 1 + size a + size b
  | star a => 1 + size a
  | _ => 1

end Re

def patterns : List String :=
  [ "a(b|c)*d", "[a-c]+x?", "(ab|ba)*", "[^ ]+@[a-z]+\\.com", "\\d\\d*-\\d+", "(a|b)*abb", "x.y.z", "(foo|bar|baz)+[0-9]",
    "[a-f0-9]+", "\\w+ \\w+", "((a?)*b)*c", "a*a*a*b" ]

def alphabet : Array Char := "abcdefx yz.@-0123456789".toList.toArray

def genText (seed : UInt64) (n : Nat) : String := Id.run do
  let mut s := ""
  let mut x := seed
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    s := s.push alphabet[((x >>> 33).toNat) % alphabet.size]!
  return s

def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 200
  let mut h : UInt64 := 1469598103934665603
  let mut totalMatches := 0
  let mut full := 0
  let mut rejected := 0
  for src in patterns do
    match Re.parse src with
    | .error e => IO.println e; return 1
    | .ok r =>
      let mut m := 0
      for k in [0:n] do
        let t := genText (k.toUInt64 + 17) 60
        let ms := r.findAll t
        m := m + ms.length
        for (i, l) in ms do h := (h ^^^ (i * 131 + l).toUInt64) * 1099511628211
        if r.matchesFull (t.take 6).toString then full := full + 1
      totalMatches := totalMatches + m
      IO.println s!"{src}: size={r.size} matches={m}"
  for bad in ["(ab", "a)", "*a", "[a-", "\\"] do
    match Re.parse bad with
    | .ok _ => IO.println s!"accepted bad pattern {bad}"
    | .error e => rejected := rejected + 1; IO.println e
  IO.println s!"texts={n} matches={totalMatches} full={full} rejected={rejected} hash={h}"
  return 0
