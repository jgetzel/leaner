import Leaner.Annot.Expect
@[noinline, expect decl,
  noc "l_String_Slice_toNat_x3f\\(x_",
  noc "hpl_(slice_is_nat|slice_to_nat|split_on_aux)\\(",
  noc "lean_alloc_ctor\\(0, 3, 0\\)" in "^tn$",
  c "String_Slice_isNat_spec__0___redArg___hpl__lib___hpl__pa" in "^tn$",
  c "String_Slice_toNat_x3f_spec__0___redArg___hpl__lib___hpl__pa" in "^tn$",
  c "hpl_l_HplRt_String_get[A-Za-z0-9_]*\\(x_",
  c "hpl_l_HplRt_String_next[A-Za-z0-9_]*\\(x_",
  c "hpl_l_HplRt_String_push[A-Za-z0-9_]*\\(x_",
  c "hpl_l_HplRt_String_append[A-Za-z0-9_]*\\(x_",
  c "hpl_rt_str_alloc\\(x_",
  noc "lean_string_(utf8_get|utf8_next|push|append|utf8_extract_fast)\\(x_",
  cflags "-DHPL_RT_STR_CHECK" err "^rt-str-inplace [1-9]"]
def tn (s : String) : Option Nat := s.toNat?
@[noinline, expect decl]
def isn (s : String) : Bool := s.isNat
@[noinline, expect decl]
def len (s : String) : Nat := s.length
@[noinline, expect decl]
def dr (s : String) (n : Nat) : String := (s.drop n).copy
@[noinline, expect decl]
def tk (s : String) (n : Nat) : String := (s.take n).copy

@[noinline, expect decl]
def eq (a b : String) : Bool := a == b

@[noinline, expect decl]
def pu (s : String) (c : Char) : String := s.push c
@[noinline, expect decl]
def ap (a b : String) : String := a ++ b
@[noinline, expect decl]
def gt (s : String) (i : Nat) : Char := String.Pos.Raw.get s ⟨i⟩
@[noinline, expect decl]
def nx (s : String) (i : Nat) : Nat := (String.Pos.Raw.next s ⟨i⟩).byteIdx

def cases : List String :=
  ["", "0", "5", "05", "587", "1_000", "100_000_000", "-587", " 5", "2+3", "0xff", "_123", "123_", "12__34", "١٢٣", "12é", "é", "日本語",
   "😀x", "99999999999999999999999999", "1_2_3", "a", "12\n", "٣", "x😀y"]

@[expect run,
  variant "-Z" "disable=native,namerules",
  noc "hpl_(slice_is_nat|slice_to_nat|split_on_aux|float_of_nat|ba_push|fa_push|fa_fill|string_of_array|arr_extract|arr_reverse|arr_append|arr_cat|arr_revpre|arr_rotl)\\((x_|NULL)|___hpl__(rep|cnte?)__" under "-Z disable=native,namerules",
  c "hpl_l_HplRt_String_append[A-Za-z0-9_]*\\(x_" under "-Z disable=native,namerules"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  for s in cases do
    IO.println s!"{repr s} {repr (tn s)} {isn s} {len s} {repr (dr s (1 + z))} {repr (tk s (2 + z))} {repr (dr s (7 + z))}"
  for n in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 40] do
    let a := String.ofList ((List.range (n + z)).map fun i => Char.ofNat (97 + i % 26))
    let b := String.ofList ((List.range (n + z)).map fun i => Char.ofNat (97 + i % 26))
    let diffs := (List.range n).map fun k => eq a (String.ofList ((List.range n).map fun i => Char.ofNat (if i == k then 65 else 97 + i % 26)))
    IO.println s!"eq {n} {eq a a} {eq a b} {eq a (b ++ "x")} {eq (a ++ "é") (b ++ "é")} {diffs.map (·.toNat)}"
  let mut acc := ""
  let mut keep : Array String := #[]
  for i in [0:40 + z] do
    acc := pu acc (if i % 7 == 3 then 'é' else if i % 11 == 5 then '😀' else if i == 20 then Char.ofNat 0 else Char.ofNat (97 + i % 26))
    if i % 3 == 0 then keep := keep.push acc
    acc := ap acc (cases[i % cases.length]!)
    if i % 5 == 0 then keep := keep.push acc
    acc := ap acc ""
  IO.println s!"{repr acc} {acc.length} {acc.utf8ByteSize}"
  IO.println s!"{keep.map (·.length)} {repr keep[5]!} {repr (ap "" acc == acc)} {repr (pu "lit" 'x')} {repr (ap "lit" "éral")}"
  let sh := keep[7]!
  let mut rs := #[pu sh 'x', pu sh 'é', ap sh sh, ap sh "lit", ap sh "", ap "" "", ap "" sh, pu "" 'a', pu "é" 'b', ap "日" "😀", pu sh.markLinear 'q', ap sh.markLinear "é"]
  for i in [0:30 + z] do
    rs := rs.map fun r => if i % 2 == 0 then pu r (Char.ofNat (65 + i)) else ap r "é+"
  IO.println s!"{rs.map fun r => (r.length, r.utf8ByteSize)} {repr rs[2]!} {repr rs[7]!} {repr sh} {sh == keep[7]!}"
  let mut room := #[]
  for k in [0:40 + z] do
    let held := toString (10 ^ (k % 19) + k)
    let sh := pu held (Char.ofNat (65 + k % 26))
    let sa := ap held (if k % 2 == 0 then "-é" else "")
    let mut e := toString (3 * 10 ^ (k % 19) + k)
    for j in [0:k % 9 + z] do
      e := if j % 3 == 2 then ap e cases[j]! else pu e (if j % 4 == 3 then 'ü' else Char.ofNat (97 + j))
    room := room.push (held, sh, sa, e, e.length, e.utf8ByteSize)
  IO.println s!"{room.toList}"
  let t := "aé日😀b" ++ (if z == 0 then "" else "x")
  IO.println s!"{(List.range (t.utf8ByteSize + 3)).map fun i => (gt t (i + z), nx t (i + z))}"
  IO.println s!"{gt t (2 ^ 64 + z)} {nx t (2 ^ 64 + z)} {gt "" z} {nx "" z}"
  return 0
