import Leaner.Annot.Expect
import Std.Data.HashMap

def fill (n : Nat) : Std.HashMap UInt64 UInt64 := Id.run do
  let mut m : Std.HashMap UInt64 UInt64 := {}
  for i in [0:n] do
    m := m.insert i.toUInt64 (i.toUInt64 * 3)
  return m

@[noinline, expect emitted] def look (m : Std.HashMap UInt64 UInt64) (k : UInt64) : UInt64 := m.getD k 0

@[noinline] def look19 (m : Std.HashMap UInt64 UInt64) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 k : UInt64) (_ : Unit) : UInt64 :=
  m.getD k 0 + a1 + a2 * a3 + a4 * a5 + a6 + a7 + a8 + a9 * a10 + a11 + a12 + a13 + a14 + a15 + a16

@[expect run, flags "--runtime" "lean", variant "--runtime" "hpl",
  c "^static const hpl_cdesc ([A-Za-z0-9_]*) = .*\\(void\\*\\)hpl_[A-Za-z0-9_]*___lam__0___hpl__r___hpl__c2\\};$" "…" "^(x_[0-9]+) = lean_alloc_closure\\(\\(void\\*\\)hpl_ft_[A-Za-z0-9_]*_2, 4, 3\\);$" "^lean_closure_set\\(\\2, 0, \\(lean_object\\*\\)&\\1\\);$" under "--runtime leaner",
  c "lean_alloc_closure\\(\\(void\\*\\)hpl_l_look19___hpl__r___hpl__c18___args, 19, 18\\);" under "--runtime leaner"]
def main (args : List String) : IO Unit := do
  let m := fill (100 + args.length)
  let mut s : UInt64 := 0
  for i in [0:200] do
    s := s + (Task.spawn fun _ => look m i.toUInt64).get
    s := s + (Task.spawn (look19 m 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 i.toUInt64 (i + 3).toUInt64)).get
  IO.println s
