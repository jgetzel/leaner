import Leaner.Annot.Expect
@[noinline, expect emitted] def sumLit (k : Nat) : Float := Id.run do
  let mut s := 0.0
  for i in [0:1000] do
    s := s + (i + k % 7).toFloat
  return s

@[noinline, expect emitted] def toF (n : Nat) : UInt64 := n.toFloat.toBits

def tabF : Array Float := #[Float.ofBits 0x3FF0000000000000, Float.ofBits 0xC008000000000000, Float.ofBits 0x0000000000000001, Float.ofBits 0x7FF0000000000000]
@[noinline, expect emitted] def atF (i : Nat) : UInt64 := (tabF[i]!).toBits
@[noinline, expect emitted] def atP (i : Nat) : UInt64 := if h : i < tabF.size then (tabF[i]'h).toBits else 7

def entry (i j : Nat) : Float := 1.0 / (((i + j) * (i + j + 1) / 2 + i + 1).toFloat)
def rowDot (i : Nat) (v : Array Float) : Float :=
  (Array.zipWith (· * ·) ((Array.range v.size).map (entry i)) v).foldl (· + ·) 0.0
@[noinline, expect emitted] def mulRows (v : Array Float) : Array Float := (Array.range v.size).map fun i => rowDot i v

@[expect run,
  c "lean_uint64_to_float\\(" in "^.*sumLit\\.spec_0\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$",
  noc "9007199254740992|Float_Model|lean_nat_|float_of_nat" in "^.*sumLit\\.spec_0\\._redArg(\\._hpl_r)?\\._hpl_t(\\._hpl_cp_[0-9]+)?\\._hpl_fast$",
  c "9007199254740992" in "^toF$",
  c "Float_Model_UnpackedFloat_ofScientific" in "^toF$",
  noc "hpl_float_of_nat",
  c "^static const double hpl_st_l_tabF\\[4\\] = \\{0x1.0000000000000p0, -0x1.8000000000000p1, 0x0.0000000000001p-1022, \\(__builtin_inf\\(\\)\\)\\};$" × 1,
  c "^static const double hpl_st_l_Float_exactlyRepresentablePowersOfTen\\[23\\] = \\{0x1.0000000000000p0, 0x1.4000000000000p3,"]
def main (args : List String) : IO Unit := do
  let k := (args.head? >>= String.toNat?).getD 3
  IO.println (sumLit k).toBits
  for n in [0, 1, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 + 1, 10 ^ 30 + k] do
    IO.println s!"{n} {toF (n + k - k)}"
  for i in [0:6] do
    IO.println s!"{i} {atF (i + k - k)} {atP (i + k - k)}"
  let w := mulRows ((Array.range (50 + k)).map fun j => (j + k).toFloat)
  IO.println s!"{w.size} {(w.foldl (· + ·) 0.0).toBits}"
