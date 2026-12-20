import Leaner.Annot.Expect
def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'

@[expect decl] def words (s : String) : List String :=
  let rec go (cur : List Char) (acc : List String) : List Char → List String
    | [] => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | c :: cs => if isSpace c then go [] (if cur.isEmpty then acc else String.ofList cur.reverse :: acc) cs
      else go (c :: cur) acc cs
  go [] [] s.toList

structure Ev where
  kind : Option String
  agent : Option String
  data : Nat
  a : Option String := none
  b : Option String := none
  c : Option String := none
  d : Option String := none

@[expect decl,
  noc "(lean|hpl)_alloc_ctor\\(1, 1, 0\\)" in "^.*told\\.spec_0(\\._hpl)?$",
  c "static const lean_string_object" in "^.*told\\.spec_0(\\._hpl)?$" × 1]
def told (es : List Ev) (n : String) : Nat :=
  ((es.filter fun e => e.kind = some "digest" && e.agent = some n).map (·.data)).foldl (· + ·) 0

@[expect decl,
  c "return l_wordsL_go___hpl__lb__[0-9]+___hpl__entry(___hpl_u)?\\(x_[0-9]+, x_0," in "^wordsL$",
  c "lean_is_exclusive\\(x_2\\)" in "^wordsL\\.go\\._hpl_lb_[0-9]+\\._hpl_entry$",
  c "lean_is_exclusive\\(x_2\\)" "^(x_[0-9]+) = x_2;" "…" "^(x_[0-9]+) = \\1;" "lean_ctor_set\\(\\2, 1, x_0\\)" in "^wordsL\\.go\\._hpl_lb_[0-9]+$"]
def wordsL (s : List Char) : List String :=
  let rec go (cur : List Char) (acc : List String) : List Char → List String
    | [] => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | c :: cs => if isSpace c then go [] (if cur.isEmpty then acc else String.ofList cur.reverse :: acc) cs
      else go (c :: cur) acc cs
  go [] [] s

@[expect run] def main : IO Unit := do
  let s := String.intercalate "  " ((List.range 40).map fun i => s!"w{i}\tx")
  IO.println s!"{words s} {words ""} {words " a "}"
  let cs := "ab cd".toList
  IO.println s!"{words (String.ofList cs)} {cs} {wordsL cs}"
  IO.println s!"{wordsL (List.replicate 5 'a' ++ [' '] ++ List.replicate 3 'b')}"
  let es := (List.range 30).map fun i =>
    { kind := if i % 3 == 0 then some "digest" else if i % 3 == 1 then some "x" else none,
      agent := if i % 2 == 0 then some "me" else some s!"a{i}", data := i : Ev }
  IO.println s!"{told es "me"} {told es "a3"} {told [] "me"}"
