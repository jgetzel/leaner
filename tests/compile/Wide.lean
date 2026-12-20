import Leaner.Annot.Expect
@[expect decl,
  c "hpl_u128_" in "^mulHi$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^mulHi$",
  cflags "-DHPL_NO_INT128"]
def mulHi (x y : UInt64) : UInt64 := (x.toNat * y.toNat / 2 ^ 64).toUInt64
@[expect decl,
  c "hpl_u128_" in "^div128$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^div128$"]
def div128 (hi lo d : UInt64) : UInt64 := ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat).toUInt64
@[expect decl,
  c "hpl_u128_" in "^mod128$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^mod128$"]
def mod128 (hi lo d : UInt64) : UInt64 := ((hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat).toUInt64
@[expect decl,
  c "hpl_u128_" in "^mulAddHi$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^mulAddHi$"]
def mulAddHi (x y a b : UInt64) : UInt64 := ((x.toNat * y.toNat + a.toNat + b.toNat) >>> 64).toUInt64
@[expect decl,
  c "hpl_u128_" in "^mulSubLo$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^mulSubLo$"]
def mulSubLo (x y z : UInt64) : UInt64 := (x.toNat * y.toNat - z.toNat).toUInt64
@[expect decl,
  c "hpl_u128_" in "^shlAdd$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^shlAdd$"]
def shlAdd (x y : UInt64) : UInt64 := ((x.toNat <<< 60 + y.toNat) >>> 3).toUInt64
@[expect decl,
  c "hpl_u128_" in "^lo32$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^lo32$"]
def lo32 (x y : UInt64) : UInt32 := (x.toNat * y.toNat).toUInt32
@[expect decl,
  c "hpl_u128_" in "^prodLt$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^prodLt$"]
def prodLt (x y z w : UInt64) : Bool := x.toNat * y.toNat < z.toNat * w.toNat
@[expect decl,
  c "hpl_u128_" in "^prodLe$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^prodLe$"]
def prodLe (x y z w : UInt64) : Bool := x.toNat * y.toNat ≤ z.toNat * w.toNat
@[expect decl,
  c "hpl_u128_" in "^prodEq$",
  noc "lean_nat_|lean_uint64_to_nat|lean_usize_of_nat" in "^prodEq$"]
def prodEq (x y z w : UInt64) : Bool := x.toNat * y.toNat == z.toNat * w.toNat
@[expect decl,
  c "lean_nat_" in "^mul3Hi$"]
def mul3Hi (x y z : UInt64) : UInt64 := ((x.toNat * y.toNat * z.toNat) >>> 128).toUInt64
@[expect decl,
  c "lean_nat_" in "^divWide$"]
def divWide (hi lo x y : UInt64) : UInt64 := ((hi.toNat * 2 ^ 64 + lo.toNat) / (x.toNat * y.toNat + 1)).toUInt64
@[expect decl,
  c "lean_nat_" in "^mulNat$"]
def mulNat (x y : UInt64) : Nat := x.toNat * y.toNat

@[expect run]
def main (args : List String) : IO Unit := do
  let n := args.length.toUInt64
  let ws : List UInt64 := [0, 1, 2, 77, 0xFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF,
    0x123456789abcdef1, 0xfedcba9876543210].map (· + n)
  for x in ws do
    for y in ws do
      IO.println s!"{x} {y}: {mulHi x y} {lo32 x y} {mulSubLo x y y} {shlAdd x y} {prodLt x y y x} {prodLe x y x x} {prodEq x y y x} {mulNat x y}"
      for z in ws do
        IO.println s!"  {z}: {div128 x y z} {mod128 x y z} {mulAddHi x y z z} {mul3Hi x y z} {divWide x y z x}"
