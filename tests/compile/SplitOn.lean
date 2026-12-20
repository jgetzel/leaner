import Leaner.Annot.Expect
@[noinline, expect decl,
  noc "l_String_splitOnAux\\(x_",
  noc "hpl_split_on_aux\\("]
def sp (s sep : String) : List String := s.splitOn sep

def cases : List (String × String) :=
  [("a,b,c", ","), ("", ","), (",", ","), (",,a,,", ","), ("abc", ""), ("abc", "abcd"), ("ababcab", "abc"), ("aaab", "aab"),
   ("aaaa", "aa"), ("aaa", "aa"), ("a--b---c", "--"), ("héllo wörld é é", " é"), ("日本語,日本,語", "日本"), ("😀x😀😀y", "😀😀"),
   ("xxéxxéé", "xéé"), ("abab", "abab"), ("ab", "b"), ("line1\nline2\n\nline4\n", "\n"), ("a.b", "."), ("1.50", "."), ("aéb", "é"), ("éé", "é"), ("no-separator-here", "?"), ("/api/foods", "?"), ("é", "x")]

@[expect run,
  variant "-Z" "disable=native,namerules",
  noc "hpl_(slice_is_nat|slice_to_nat|split_on_aux|float_of_nat|ba_push|fa_push|fa_fill|string_of_array|arr_extract|arr_reverse|arr_append|arr_cat|arr_revpre|arr_rotl)\\((x_|NULL)|___hpl__(rep|cnte?)__" under "-Z disable=native,namerules",
  noc "l_String_splitOnAux\\(x_" under "-Z disable=native,namerules",
  c "^(x_[0-9]+) = x_0;" "…" "lean_string_utf8_get_fast\\(\\1," "…" "lean_string_utf8_next_fast\\(\\1," "…" "lean_string_utf8_next_fast\\(\\1," in "^sp$" under "-Z disable=native,namerules",
  noc "^(x_[0-9]+) = x_0;" "…" "HplRt_String_next[A-Za-z0-9_]*\\(\\1," in "^sp$" under "-Z disable=native,namerules",
  noc "HplRt_String_next[A-Za-z0-9_]*\\(x_0," in "^sp$" under "-Z disable=native,namerules"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  for (s, p) in cases do
    IO.println s!"{repr s} {repr p} {repr (sp s p)}"
  IO.println s!"{(sp (String.ofList (List.replicate (100 + z) 'a')) "aaa").map String.length}"
  return 0
