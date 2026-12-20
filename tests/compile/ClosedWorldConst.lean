import Leaner.Annot.Expect
def table : Array Nat := (List.range 20000).toArray
def bigNat : Nat := 2 ^ 70 + 12345
def bigInt : Int := -(2 ^ 80) - 7
def midInt : Int := -(2 ^ 40)
def edge : List Int := [2 ^ 31, -(2 ^ 31) - 1, -(2 ^ 31), 2 ^ 63, -(2 ^ 64)]
def huge : Array Nat := Array.replicate 140000 7
def fns : List (Nat → Nat) := (List.range 3).map fun i => (· + i)
def th : Thunk Nat := Thunk.mk fun _ => 6 * 7
def k64 : UInt64 := 0xFEDCBA9876543210
def kf : Float := 2.5
def ku : USize := 12345
def kf32 : Float32 := 0.75
initialize kInit : UInt64 ← pure 99

@[noinline] def at_ (i : Nat) : Nat := table[i % 20000]! + huge[i % 140000]!
@[noinline] def useBig (k : Nat) : Nat := bigNat % (k + 2) + (bigInt % (k + 3)).toNat + (midInt % (k + 5)).toNat + (edge.map (· % ((k : Int) + 7))).foldl (· + ·.toNat) 0
@[noinline] def useFns (k : Nat) : Nat := (fns.map (· k)).foldl (· + ·) 0
@[noinline] def useTh (k : Nat) : Nat := th.get + k
@[noinline] def pick {α : Type} (b : Bool) (x y : α) : α := if b then x else y
@[noinline] def boxes (k : Nat) : Nat :=
  (pick (k == 0) 'q' 'r').toNat + (pick (k == 1) (77 : UInt64) k64).toNat + (pick (k == 2) kf 1.5).toUInt64.toNat +
  (pick (k == 3) ku 7).toNat + (pick (k == 4) kf32 0.25 * 4).toUInt64.toNat * 1000 + (pick (k == 5) kInit 3).toNat
initialize kS : String ← pure "hello"
@[noinline] def onceLen (k : Nat) : Nat := "abcdefghij".toList.length + k
@[noinline] def onceInit (k : Nat) : Nat := kS.utf8ByteSize * bigNat + k
@[noinline] def onceClo (fs : Array (Nat → Nat)) (k : Nat) : Nat := fs[k]! k
@[noinline] def onceArr (a : Array (Array Nat)) (i : Nat) : Array Nat := (a[i]!).push 5
@[noinline] def strBor (s : @& String) : Bool := s == "needle"
@[noinline] def lit (k : Nat) : Nat := if k == 0 then 9223372036854775808 else 340282366920938463463374607431768211455 + k

@[expect run, flags "--runtime" "lean",
  variant "-Z" "bignum=lean",
  variant "-Z" "bignum=gmp",
  variant "--runtime" "hpl" "-Z" "allow-rt",
  variant "--split" "3",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval table baked " under "--explain",
  herr " open-[a-z]* .*callee=table " under "--explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigNat baked " under "--explain",
  herr " open-[a-z]* .*callee=bigNat " under "--explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigInt baked " under "--explain",
  herr " open-[a-z]* .*callee=bigInt " under "--explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval midInt baked " under "--explain",
  herr " open-[a-z]* .*callee=midInt " under "--explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval edge baked " under "--explain",
  herr " open-[a-z]* .*callee=edge " under "--explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval fns baked " under "--explain",
  herr " open-[a-z]* .*callee=fns " under "--explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval th baked " under "--explain",
  herr " open-[a-z]* .*callee=th " under "--explain" × 0,
  c "^static const struct \\{ lean_object h; int alloc; int size; const uint64_t\\* d; uint64_t l\\[[0-9]*\\]; \\} ([A-Za-z0-9_]+) = " "…" "^if \\(sizeof\\(void\\*\\) == 8\\) \\{$" "^x_[0-9]+ = \\(lean_object\\*\\)&\\1;$" ≥ 2,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval (k64|kf|ku|kf32) baked " under "--explain" × 4,
  noc "boxed__const__",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval onceLen\\._hpl_closed_[0-9a-f]+ baked " under "--explain",
  noc "onceLen___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval onceInit\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--explain",
  c "onceInit___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)",
  noc "onceClo___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)",
  c "^static const lean_closure_object l_onceClo___k[0-9_]+ = " in "^onceClo$",
  noc "lean_alloc_closure" in "^onceClo$",
  c "^static const lean_string_object (l_strBor___k[0-9_]+) = " "…" "= \\(lean_object\\*\\)&\\1;$" in "^strBor$",
  noc "(lean|hpl)_dec|lean_inc" in "^strBor$" except "^lean_dec\\(a[0-9]+\\);$",
  c "static const struct \\{ lean_object h; lean_object\\* v; lean_object\\* c; \\} hpl_g_[0-9a-f]*_[0-9]* = \\{\\{\\.m_rc = 0, \\.m_cs_sz = 24, \\.m_other = 0, \\.m_tag = 251\\}, \\(\\(lean_object\\*\\)\\(size_t\\)UINT64_C\\(85\\)\\), NULL\\};" × 1,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval huge kept .*why=more than 1048576 bytes" under "--explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval table baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=table " under "-Z bignum=lean --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigNat baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=bigNat " under "-Z bignum=lean --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigInt baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=bigInt " under "-Z bignum=lean --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval midInt baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=midInt " under "-Z bignum=lean --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval edge baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=edge " under "-Z bignum=lean --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval fns baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=fns " under "-Z bignum=lean --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval th baked " under "-Z bignum=lean --explain",
  herr " open-[a-z]* .*callee=th " under "-Z bignum=lean --explain" × 0,
  c "^static const struct \\{ lean_object h; int alloc; int size; const uint64_t\\* d; uint64_t l\\[[0-9]*\\]; \\} ([A-Za-z0-9_]+) = " "…" "^if \\(sizeof\\(void\\*\\) == 8\\) \\{$" "^x_[0-9]+ = \\(lean_object\\*\\)&\\1;$" under "-Z bignum=lean" ≥ 2,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval (k64|kf|ku|kf32) baked " under "-Z bignum=lean --explain" × 4,
  noc "boxed__const__" under "-Z bignum=lean",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval onceLen\\._hpl_closed_[0-9a-f]+ baked " under "-Z bignum=lean --explain",
  noc "onceLen___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "-Z bignum=lean",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval onceInit\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "-Z bignum=lean --explain",
  c "onceInit___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "-Z bignum=lean",
  noc "onceClo___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "-Z bignum=lean",
  c "^static const lean_closure_object l_onceClo___k[0-9_]+ = " in "^onceClo$" under "-Z bignum=lean",
  noc "lean_alloc_closure" in "^onceClo$" under "-Z bignum=lean",
  c "^static const lean_string_object (l_strBor___k[0-9_]+) = " "…" "= \\(lean_object\\*\\)&\\1;$" in "^strBor$" under "-Z bignum=lean",
  noc "(lean|hpl)_dec|lean_inc" in "^strBor$" under "-Z bignum=lean" except "^lean_dec\\(a[0-9]+\\);$",
  c "static const struct \\{ lean_object h; lean_object\\* v; lean_object\\* c; \\} hpl_g_[0-9a-f]*_[0-9]* = \\{\\{\\.m_rc = 0, \\.m_cs_sz = 24, \\.m_other = 0, \\.m_tag = 251\\}, \\(\\(lean_object\\*\\)\\(size_t\\)UINT64_C\\(85\\)\\), NULL\\};" under "-Z bignum=lean" × 1,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval huge kept .*why=more than 1048576 bytes" under "-Z bignum=lean --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval table baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=table " under "-Z bignum=gmp --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigNat baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=bigNat " under "-Z bignum=gmp --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigInt baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=bigInt " under "-Z bignum=gmp --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval midInt baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=midInt " under "-Z bignum=gmp --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval edge baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=edge " under "-Z bignum=gmp --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval fns baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=fns " under "-Z bignum=gmp --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval th baked " under "-Z bignum=gmp --explain",
  herr " open-[a-z]* .*callee=th " under "-Z bignum=gmp --explain" × 0,
  c "^static const struct \\{ lean_object h; int alloc; int size; const uint64_t\\* d; uint64_t l\\[[0-9]*\\]; \\} ([A-Za-z0-9_]+) = " "…" "^if \\(sizeof\\(void\\*\\) == 8\\) \\{$" "^x_[0-9]+ = \\(lean_object\\*\\)&\\1;$" under "-Z bignum=gmp" ≥ 2,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval (k64|kf|ku|kf32) baked " under "-Z bignum=gmp --explain" × 4,
  noc "boxed__const__" under "-Z bignum=gmp",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval onceLen\\._hpl_closed_[0-9a-f]+ baked " under "-Z bignum=gmp --explain",
  noc "onceLen___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "-Z bignum=gmp",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval onceInit\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "-Z bignum=gmp --explain",
  c "onceInit___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "-Z bignum=gmp",
  noc "onceClo___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "-Z bignum=gmp",
  c "^static const lean_closure_object l_onceClo___k[0-9_]+ = " in "^onceClo$" under "-Z bignum=gmp",
  noc "lean_alloc_closure" in "^onceClo$" under "-Z bignum=gmp",
  c "^static const lean_string_object (l_strBor___k[0-9_]+) = " "…" "= \\(lean_object\\*\\)&\\1;$" in "^strBor$" under "-Z bignum=gmp",
  noc "(lean|hpl)_dec|lean_inc" in "^strBor$" under "-Z bignum=gmp" except "^lean_dec\\(a[0-9]+\\);$",
  c "static const struct \\{ lean_object h; lean_object\\* v; lean_object\\* c; \\} hpl_g_[0-9a-f]*_[0-9]* = \\{\\{\\.m_rc = 0, \\.m_cs_sz = 24, \\.m_other = 0, \\.m_tag = 251\\}, \\(\\(lean_object\\*\\)\\(size_t\\)UINT64_C\\(85\\)\\), NULL\\};" under "-Z bignum=gmp" × 1,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval huge kept .*why=more than 1048576 bytes" under "-Z bignum=gmp --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval table baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=table " under "--runtime leaner -Z allow-rt --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigNat baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=bigNat " under "--runtime leaner -Z allow-rt --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigInt baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=bigInt " under "--runtime leaner -Z allow-rt --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval midInt baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=midInt " under "--runtime leaner -Z allow-rt --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval edge baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=edge " under "--runtime leaner -Z allow-rt --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval fns baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=fns " under "--runtime leaner -Z allow-rt --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval th baked " under "--runtime leaner -Z allow-rt --explain",
  herr " open-[a-z]* .*callee=th " under "--runtime leaner -Z allow-rt --explain" × 0,
  c "^static const struct \\{ lean_object h; int alloc; int size; const uint64_t\\* d; uint64_t l\\[[0-9]*\\]; \\} ([A-Za-z0-9_]+) = " "…" "^if \\(sizeof\\(void\\*\\) == 8\\) \\{$" "^x_[0-9]+ = \\(lean_object\\*\\)&\\1;$" under "--runtime leaner -Z allow-rt" ≥ 2,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval (k64|kf|ku|kf32) baked " under "--runtime leaner -Z allow-rt --explain" × 4,
  noc "boxed__const__" under "--runtime leaner -Z allow-rt",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval onceLen\\._hpl_closed_[0-9a-f]+ baked " under "--runtime leaner -Z allow-rt --explain",
  noc "onceLen___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "--runtime leaner -Z allow-rt",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval Nat\\.reprFast\\._hpl_closed_[0-9a-f]+ baked " under "--runtime leaner -Z allow-rt --explain",
  noc "Nat_reprFast___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "--runtime leaner -Z allow-rt",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval Array\\.instInhabited\\._redArg\\._hpl_lib baked " under "--runtime leaner -Z allow-rt --explain",
  noc "Array_instInhabited___redArg___hpl__lib[_a-zA-Z0-9]*___once\\(void\\)" under "--runtime leaner -Z allow-rt",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval onceInit\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--runtime leaner -Z allow-rt --explain",
  c "onceInit___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "--runtime leaner -Z allow-rt",
  noc "onceClo___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*___once\\(void\\)" under "--runtime leaner -Z allow-rt",
  c "^static const lean_closure_object l_onceClo___k[0-9_]+ = " in "^onceClo$" under "--runtime leaner -Z allow-rt",
  noc "lean_alloc_closure" in "^onceClo$" under "--runtime leaner -Z allow-rt",
  c "^static const lean_string_object ([a-zA-Z0-9_]+___k[0-9_]+) = .*\"needle\"" "…" "= \\(lean_object\\*\\)&\\1;$" in "HplRt\\.String\\.decEq" under "--runtime leaner -Z allow-rt",
  noc "(lean|hpl)_dec|lean_inc" in "^strBor$" under "--runtime leaner -Z allow-rt" except "^lean_dec\\(a[0-9]+\\);$",
  c "static const struct \\{ lean_object h; lean_object\\* v; lean_object\\* c; \\} hpl_g_[0-9a-f]*_[0-9]* = \\{\\{\\.m_rc = 0, \\.m_cs_sz = 24, \\.m_other = 0, \\.m_tag = 251\\}, \\(\\(lean_object\\*\\)\\(size_t\\)UINT64_C\\(85\\)\\), NULL\\};" under "--runtime leaner -Z allow-rt" × 1,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval huge kept .*why=more than 1048576 bytes" under "--runtime leaner -Z allow-rt --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval table baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=table " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigNat baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=bigNat " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval bigInt baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=bigInt " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval midInt baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=midInt " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval edge baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=edge " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval fns baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=fns " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval th baked " under "--split 3 --explain",
  herr " open-[a-z]* .*callee=th " under "--split 3 --explain" × 0,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval (k64|kf|ku|kf32) baked " under "--split 3 --explain" × 4,
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval onceLen\\._hpl_closed_[0-9a-f]+ baked " under "--split 3 --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval Nat\\.reprFast\\._hpl_closed_[0-9a-f]+ baked " under "--split 3 --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9?]+ consteval Array\\.instInhabited\\._redArg\\._hpl_lib baked " under "--split 3 --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval onceInit\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--split 3 --explain",
  herr "^tests/compile/ClosedWorldConst\\.lean:[0-9]+ consteval huge kept .*why=more than 1048576 bytes" under "--split 3 --explain"]
def main : IO Unit := do
  IO.println s!"{at_ 19999} {useBig 10} {useFns 4} {useTh 1} {(List.range 7).map boxes} {lit 0} {lit 1} {bigNat} {bigInt} {edge}"
  IO.println s!"{onceLen 1} {onceInit 1} {onceClo #[(· + 1)] 0} {onceArr #[] 0} {onceArr #[] 0} {(2 : Nat) ^ 64 + 1} {strBor "x"} {strBor "needle"}"