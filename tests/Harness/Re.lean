import Lean

namespace Harness.Re

inductive Re where
  | chr (c : Char)
  | any
  | cls (neg : Bool) (rs : List (Char × Char))
  | seq (xs : List Re)
  | alt (xs : List Re)
  | star (r : Re)
  | plus (r : Re)
  | opt (r : Re)
  | bol
  | eol
  | grp (n : Nat) (r : Re)
  | bref (n : Nat)

abbrev Caps := Array (List Char)

def noCaps : Caps := Array.replicate 10 []

instance : Inhabited Re := ⟨.any⟩

def escChar : Char → Char
  | 't' => '\t'
  | 'n' => '\n'
  | c => c

partial def parseCls (cs : List Char) (acc : List (Char × Char)) : List (Char × Char) × List Char :=
  match cs with
  | ']' :: r => (acc, r)
  | '\\' :: c :: r => parseCls r ((escChar c, escChar c) :: acc)
  | a :: '-' :: b :: r => if b == ']' then parseCls ('-' :: b :: r) ((a, a) :: acc) else parseCls r ((a, b) :: acc)
  | a :: r => parseCls r ((a, a) :: acc)
  | [] => (acc, [])

mutual
partial def parseAlt (cs : List Char) (alts : List Re) : Re × List Char :=
  let (s, r) := parseSeq cs []
  match r with
  | '|' :: r => parseAlt r (alts ++ [s])
  | _ => (if alts.isEmpty then s else .alt (alts ++ [s]), r)

partial def parseSeq (cs : List Char) (acc : List Re) : Re × List Char :=
  match cs with
  | [] => (.seq acc, [])
  | '|' :: _ => (.seq acc, cs)
  | ')' :: _ => (.seq acc, cs)
  | _ =>
    let (a, r) := parseAtom cs
    let (a, r) := match r with
      | '*' :: r => (Re.star a, r)
      | '+' :: r => (Re.plus a, r)
      | '?' :: r => (Re.opt a, r)
      | _ => (a, r)
    parseSeq r (acc ++ [a])

partial def parseAtom (cs : List Char) : Re × List Char :=
  match cs with
  | '^' :: r => (.bol, r)
  | '$' :: r => (.eol, r)
  | '.' :: r => (.any, r)
  | '(' :: r => let (a, r) := parseAlt r []; (.grp 0 a, r.drop 1)
  | '[' :: '^' :: r => let (x, r) := parseCls r []; (.cls true x, r)
  | '[' :: r => let (x, r) := parseCls r []; (.cls false x, r)
  | '\\' :: 'd' :: r => (.cls false [('0', '9')], r)
  | '\\' :: 'D' :: r => (.cls true [('0', '9')], r)
  | '\\' :: 's' :: r => (.cls false [(' ', ' '), ('\t', '\t')], r)
  | '\\' :: 'S' :: r => (.cls true [(' ', ' '), ('\t', '\t')], r)
  | '\\' :: 'w' :: r => (.cls false [('a', 'z'), ('A', 'Z'), ('0', '9'), ('_', '_')], r)
  | '\\' :: c :: r => if c.isDigit && c != '0' then (.bref (c.toNat - 48), r) else (.chr (escChar c), r)
  | c :: r => (.chr c, r)
  | [] => (.seq [], [])
end

partial def numberRe : Re → Nat → Re × Nat
  | .grp _ x, n =>
    let (y, m) := numberRe x (n + 1)
    (.grp n y, m)
  | .seq xs, n => (fun (ys, m) => (.seq ys, m)) (numberRes xs n)
  | .alt xs, n => (fun (ys, m) => (.alt ys, m)) (numberRes xs n)
  | .star x, n => (fun (y, m) => (.star y, m)) (numberRe x n)
  | .plus x, n => (fun (y, m) => (.plus y, m)) (numberRe x n)
  | .opt x, n => (fun (y, m) => (.opt y, m)) (numberRe x n)
  | r, n => (r, n)
where
  numberRes : List Re → Nat → List Re × Nat
    | [], n => ([], n)
    | x :: xs, n =>
      let (y, m) := numberRe x n
      let (ys, k) := numberRes xs m
      (y :: ys, k)

partial def reM (r : Re) (pre : List Char) (s : List Char) (cs : Caps) (k : List Char → Caps → Option Caps) : Option Caps :=
  match r with
  | .chr c => match s with | d :: t => if c == d then k t cs else none | [] => none
  | .any => match s with | _ :: t => k t cs | [] => none
  | .cls neg rs => match s with
    | d :: t => if (rs.any fun (a, b) => a ≤ d && d ≤ b) != neg then k t cs else none
    | [] => none
  | .seq [] => k s cs
  | .seq (x :: xs) => reM x pre s cs fun t c => reM (.seq xs) pre t c k
  | .alt xs => xs.findSome? fun x => reM x pre s cs k
  | .star x => (reM x pre s cs (fun t c => if t.length < s.length then reM (.star x) pre t c k else none)).orElse fun _ => k s cs
  | .plus x => reM x pre s cs fun t c => reM (.star x) pre t c k
  | .opt x => (reM x pre s cs k).orElse fun _ => k s cs
  | .bol => if pre.isEmpty then k s cs else none
  | .eol => if s.isEmpty then k s cs else none
  | .grp n x => reM x pre s cs fun t c => k t (c.setIfInBounds n (s.take (s.length - t.length)))
  | .bref n =>
    let w := cs.getD n []
    if s.take w.length == w then k (s.drop w.length) cs else none

def groupsOf (pat : String) : Nat :=
  let (r, _) := parseAlt pat.toList []
  (numberRe r 0).2

def reFindC (pat : String) (line : String) (cs : Caps) (base : Nat := 1) : Option Caps :=
  let (r, _) := parseAlt pat.toList []
  let r := (numberRe r base).1
  let rec go (pre : List Char) (s : List Char) (fuel : Nat) : Option Caps :=
    (reM r pre s cs fun _ c => some c).orElse fun _ => match fuel, s with
      | fuel + 1, c :: t => go (c :: pre) t fuel
      | _, _ => none
  go [] line.toList (line.length + 1)

def reFind (pat : String) (line : String) : Bool := (reFindC pat line noCaps).isSome

def reLongest (r : Re) (pre s : List Char) : Option Nat :=
  (List.range (s.length + 1)).reverse.find? fun n => (reM r pre s noCaps fun t c => if t.length == s.length - n then some c else none).isSome

def reSub (pat repl : String) (line : String) : String :=
  let (r, _) := parseAlt pat.toList []
  let r := (numberRe r 1).1
  let rec go (s : List Char) (acc : List Char) (fuel : Nat) : List Char :=
    match fuel, s with
    | 0, _ => acc.reverse ++ s
    | _, [] => acc.reverse
    | fuel + 1, c :: t =>
      match reLongest r acc s with
      | some n => if n == 0 then go t (c :: acc) fuel else go (s.drop n) (repl.toList.reverse ++ acc) fuel
      | none => go t (c :: acc) fuel
  String.ofList (go line.toList [] (line.length + 1))

def reDel (pat : String) (line : String) : String := reSub pat "" line

def ReSpec : Prop :=
  (∀ s, reFind "" s = true) ∧
  (∀ p s, reDel p s = reSub p "" s) ∧
  (∀ p s, reFind p s = (reFindC p s noCaps).isSome)

end Harness.Re
