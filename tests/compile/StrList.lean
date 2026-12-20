import Leaner.Annot.Expect
def step (n : Nat) (c : Char) : Nat := if c == ',' then n + 1 else n * 3 + c.toNat

@[noinline, expect decl,
  c "___hpl__str" in "^count(\\._hpl)?$",
  noc "lean_string_data|String_toList" in "^count(\\._hpl)?$"]
def count (s : String) : Nat := Id.run do
  let mut n := 0
  for c in s.toList do
    n := step n c
  return n

@[noinline, expect decl,
  c "___hpl__str" in "^fold(\\._hpl)?$",
  noc "lean_string_data|String_toList" in "^fold(\\._hpl)?$"]
def fold (s : String) : Nat := s.toList.foldl step 7

@[noinline, expect decl,
  c "___hpl__str" in "^firstBig(\\._hpl)?$",
  noc "lean_string_data|String_toList" in "^firstBig(\\._hpl)?$"]
def firstBig (s : String) : Option Char := Id.run do
  for c in s.toList do
    if c.toNat > 0x7ff then return some c
  return none

@[noinline, expect decl,
  c "___hpl__str" in "^commas(\\._hpl)?$",
  noc "lean_string_data|String_toList" in "^commas(\\._hpl)?$"]
def commas (s : String) : String × Nat := Id.run do
  let mut out := ""
  let mut k := 0
  for c in s.toList do
    if c == ',' then k := k + 1 else out := out.push c.toUpper
  return (out, k)

@[noinline, expect decl,
  c "lean_string_data|String_toList" in "^twice(\\._hpl)?$"]
def twice (s : String) : Nat := let l := s.toList; l.length + l.foldl step 0

@[expect run]
def main : IO Unit := do
  for s in ["", "a,b,,c", "héllo,wörld", "日本語,テスト", "x😀y,😀", "abc\n\"q\"\r"] do
    IO.println s!"{count s} {fold s} {firstBig s} {commas s} {twice s}"
