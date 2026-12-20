import Leaner.Annot.Expect
@[noinline] def esc (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | c => if c.toNat < 32 then "\\u00" ++ String.singleton (Nat.digitChar (c.toNat / 16)) ++ String.singleton (Nat.digitChar (c.toNat % 16))
         else String.singleton c

@[noinline, expect decl,
  explain "acc" "x_*" "esc" "appended" "copy=esc._hpl_acc"]
def escAll (s : String) : String := s.foldl (fun acc c => acc ++ esc c) ""

@[noinline, expect decl,
  explain "acc" "x_*" "esc" "appended" "copy=esc._hpl_acc"]
def escShared (acc : String) (c : Char) : String × String := (acc ++ esc c, acc)

@[noinline] def dbl (c : Char) (n : Nat) : String :=
  match n with
  | 0 => String.singleton c
  | n + 1 => if c.isAlpha then String.singleton c ++ dbl c n else dbl c n

@[noinline, expect decl,
  explain "acc" "x_*" "dbl" "appended" "copy=dbl._hpl_acc",
  c "l_dbl___hpl__acc(___hpl__fast)?\\(x_"]
def dblAll (s : String) (n : Nat) : String := s.foldl (fun acc c => acc ++ dbl c n) "<"

@[noinline, expect decl,
  explain "acc" "x_*" "esc" "kept" "the result has another use"]
def twice (acc : String) (c : Char) : String := let r := esc c; acc ++ r ++ r

inductive T where
  | leaf (v : Nat)
  | node (l r : T)

def build (lo n : Nat) : T :=
  if h : n ≤ 1 then .leaf lo else .node (build lo (n / 2)) (build (lo + n / 2) (n - n / 2))
termination_by n
decreasing_by all_goals omega

@[noinline, expect decl] def paren : T → String
  | .leaf v => toString v
  | .node l r => "(" ++ paren l ++ "," ++ paren r ++ ")"

@[noinline, expect decl] def swapped : T → String
  | .leaf v => String.singleton (Char.ofNat (97 + v % 26))
  | .node l r =>
    let a := swapped l
    let b := swapped r
    b ++ a

@[noinline, expect decl,
  explain "acc" "x_*" "swapped" "appended" "copy=swapped._hpl_acc"]
def swapAll (ts : List T) : String := ts.foldl (fun acc t => acc ++ swapped t) ""

@[noinline, expect decl] def mixed : T → String
  | .leaf v => if v % 2 == 0 then "" else toString v
  | .node l r => if l matches .leaf _ then mixed r ++ "|" else (mixed l).push '<' ++ mixed r

def S : Bool → Type
  | true => String
  | false => Nat

@[noinline, expect decl] def dep : (b : Bool) → Nat → S b
  | true, 0 => id (α := String) "x"
  | true, n + 1 => id (α := String) (id (α := String) (dep true n) ++ id (α := String) (dep true (n / 2)))
  | false, n => id (α := Nat) (n * 3)

def inputs : List String :=
  ["", "a", "plain text", "q\"uo\\te\n", "tab\there\x01\x1f", "é日本😀", "mixé\"😀\x02", String.ofList (List.replicate 40 'x')]

@[expect run,
  herr "^acc\\tparen\\tparen\\._hpl_acc\\tcalls=2\\tString\\.append$" under "--explain",
  herr "^acc\\tdbl\\tdbl\\._hpl_acc\\tcalls=3\\tString\\.append$" under "--explain",
  herr "^acc\\tmixed\\tmixed\\._hpl_acc\\tcalls=3\\tString\\.append$" under "--explain",
  herr "^acc\\tswapped\\tkept\\ta summand is added out of order$" under "--explain",
  herr "^acc\\tswapped\\._hpl_acc\\tx_[0-9]+\\tswapped\\tappended\\tcopy=swapped\\._hpl_acc$" under "--explain",
  c "l_paren___hpl__acc\\(x_[0-9]+, x_[0-9]+\\);" in "^paren\\._hpl_acc$",
  oracle "^oracle\\tsummary\\t.*\\tstages=[^\\t]*,acc-early,[^\\t]*\\t.*\\tfailures=0\\t"]
def main (args : List String) : IO Unit := do
  let z := args.length
  for s in inputs do
    IO.println s!"{repr (escAll s)} {repr (dblAll s (2 + z))} {repr (twice s (Char.ofNat (34 + z)))} {repr (twice s 'é')}"
    let (a, b) := escShared s (Char.ofNat (0x1F600 + z))
    IO.println s!"{repr a} {repr b} {(escShared s ('\n')).1.length}"
  IO.println s!"dep {id (α := String) (dep true (5 + z))} {id (α := Nat) (dep false (7 + z))}"
  for n in [1, 2, 5, 13 + z, 300] do
    let t := build 0 n
    IO.println s!"{paren t} {swapped t} {mixed t} {swapAll [t, build 3 (n + 1)]}"
