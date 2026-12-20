import Leaner.Annot.Expect
@[noinline, expect decl,
  c "= hpl_l_[A-Za-z0-9_]*___hpl__closed__[0-9a-f]+\\(\\);$" in "^isArr$" × 3,
  c "^static inline __attribute__\\(\\(always_inline\\)\\) lean_object\\* hpl_l_[A-Za-z0-9_]*___hpl__closed__[0-9a-f]+\\(void\\) \\{$" ≥ 3,
  noc "l_Lean_Name_mkStr" in "^isArr$",
  noc "___once" in "^isArr$"] def isArr (n : Lean.Name) : Bool := n == `Array.mkEmpty || n == `Array.replicate || n == `Lean.Name.mkStr3

@[noinline, expect decl,
  c "= lean_uint64_dec_eq\\(" in "^kind\\._hpl_slow$" × 5,
  c "= hpl_l_HplRt_Name_same[A-Za-z0-9_]*\\(" in "^kind\\._hpl_slow$" × 5,
  c "= lean_uint64_dec_eq\\(" in "^kind\\._hpl_fast$" × 5,
  c "= hpl_l_HplRt_Name_same[A-Za-z0-9_]*\\(" in "^kind\\._hpl_fast$" × 5,
  noc "lean_alloc_ctor|___once" in "^kind(\\._hpl_(slow|fast))?$",
  noc "l_Lean_Name_mkStr" in "^kind(\\._hpl_(slow|fast))?$"] def kind (f : Lean.Name) (c : Nat) : Nat :=
  let c := if f == `Nat.add then c + 1 else c
  let c := if f == `Nat.sub then c + 2 else c
  if f == `Nat.decLt || f == `Nat.decLe || f == `Nat.decEq then c + 4 else c

@[expect run] def main : IO Unit := do
  let mut c := 0
  for i in [0:100000] do
    let n := if i % 3 == 0 then `Array.mkEmpty else Lean.Name.mkStr2 "Array" (toString (i % 5))
    if isArr n then c := c + 1
    c := c + kind (if i % 2 == 0 then `Nat.sub else Lean.Name.mkStr2 "Nat" (toString (i % 3))) i % 7
  IO.println s!"{c}"
