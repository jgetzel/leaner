import Std.Internal.Parsec
import Leaner.Annot.Expect
open Std.Internal.Parsec Std.Internal.Parsec.String

@[expect decl,
  explain "strrun" "x_*" "scan=strCore._hpl_run",
  c "hpl_str_append_range\\(x_"]
partial def strCore (acc : String) : Parser String := do
  let c ← peek!
  if c == '"' then
    skip
    return acc
  else
    let c ← any
    if c == '\\' then
      let e ← any
      strCore (acc.push (if e == 'n' then '\n' else if e == 't' then '\t' else e))
    else if 0x0020 <= c.val && c.val <= 0x10ffff then
      strCore (acc.push c)
    else
      fail "unexpected character in string"

@[expect decl]
def parseStr (acc s : String) : String :=
  match (strCore acc) ⟨s, s.startPos⟩ with
  | .success it r => s!"ok {repr r} at {it.2.offset.byteIdx}"
  | .error it e => s!"error {e} at {it.2.offset.byteIdx}"

@[expect decl,
  explain "strrun" "x_*" "scan=word._hpl_run"]
partial def word (s : String) (p : String.Pos.Raw) (acc : String) : String × Nat :=
  if p.byteIdx < s.utf8ByteSize then
    let c := p.get s
    if c.isAlphanum || c == 'é' || c == '_' || c.val > 0x2000 then word s (p.next s) (acc.push c) else (acc, p.byteIdx)
  else (acc, p.byteIdx)

@[expect decl]
def wordShared (s : String) (p : Nat) (acc : String) : String × Nat × String :=
  let (r, q) := word s ⟨p⟩ acc
  (r, q, acc)

def inputs : List String :=
  ["\"abc\" tail", "\"\"", "\"a", "\"esc \\\"q \\n \\\\ \\t end\"", "\"héllo wörld 😀 日本 x\"", "\"ctl\x01\"", "\"x\"", "\"12345678\"", "\"1234567\"", "\"123456789\"", "\"tab\there\"", "\"😀\"", "\"a😀b\"", "\"unterminated é",
   "\"" ++ String.ofList (List.replicate 70 'x') ++ "\"", "\"é" ++ String.ofList (List.replicate 9 'y') ++ "é\""]

@[expect run,
  prof "\"record\":\"profile\""]
def main (args : List String) : IO Unit := do
  let z := args.length
  let pre := String.ofList (List.replicate (3 + z) 'p')
  for s in inputs do
    IO.println s!"{parseStr "" s} | {parseStr pre s} | {parseStr ("" ++ pre) s}"
    for p in [0, 1, 2, 5, s.utf8ByteSize, s.utf8ByteSize + 1] do
      let (r, q, a) := wordShared s p pre
      IO.println s!"  {p}: {repr r} {q} {repr a} {repr (word s ⟨p⟩ "").1}"
  IO.println pre
