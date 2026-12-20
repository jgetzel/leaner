import Leaner.Annot.Expect
import Leaner.Annot.NoAlloc
structure Tile where
  x : Float32
  y : Float32
  kind : UInt32
deriving Inhabited

def W : Nat := 80
def T : Float32 := 32.0
def DT : Float32 := 1.0 / 120.0
def HALF : Float32 := T * 0.5
def MASK : UInt32 := 0xff00ff
def NAMES : Array Nat := #[3, 5, 8]

@[noinline, expect decl,
  noc "lean_nat_|l_T([^A-Za-z0-9_]|$)|l_W([^A-Za-z0-9_]|$)|l_DT([^A-Za-z0-9_]|$)|l_HALF([^A-Za-z0-9_]|$)|l_MASK([^A-Za-z0-9_]|$)" in "^ix$"]
def ix (x y : Float32) : Nat := (y / T).toUInt32.toNat * W + (x / T).toUInt32.toNat
@[noinline, expect decl,
  noc "lean_nat_|l_T([^A-Za-z0-9_]|$)|l_W([^A-Za-z0-9_]|$)|l_DT([^A-Za-z0-9_]|$)|l_HALF([^A-Za-z0-9_]|$)|l_MASK([^A-Za-z0-9_]|$)" in "^kindAt\\._hpl$",
  c "_get_bang\\(" in "^kindAt\\._hpl$",
  c "\\.f2;" in "^kindAt\\._hpl$",
  noc "lean_inc" in "^kindAt\\._hpl$",
  c "lean_array_get_borrowed\\(" in "^kindAt$",
  c "lean_ctor_get_uint32\\(" in "^kindAt$",
  noc "lean_nat_|lean_inc|hpl_a[0-9]+_unbox\\(" in "^kindAt$"]
def kindAt (ts : Array Tile) (x y : Float32) : UInt32 := ts[ix x y]!.kind
@[cold, noinline, expect decl,
  c "hpl_l_kindAt" in "^firstKind$"]
def firstKind (n kind : UInt32) : UInt32 :=
  let ts := Array.replicate (n.toNat + 1) (Tile.mk 0 0 kind)
  kindAt ts 0 0
@[noinline, expect decl,
  noc "lean_nat_|l_T([^A-Za-z0-9_]|$)|l_W([^A-Za-z0-9_]|$)|l_DT([^A-Za-z0-9_]|$)|l_HALF([^A-Za-z0-9_]|$)|l_MASK([^A-Za-z0-9_]|$)" in "^mix$"]
def mix (a : UInt8) (b : UInt16) (c : UInt32) : Nat := a.toNat * 65536 + b.toNat + c.toNat * 1073741824
@[noinline, expect decl,
  c "lean_nat_mul" in "^big$"]
def big (c : UInt32) (d : UInt64) : Nat := c.toNat * 4294967296 * 4294967296 + d.toNat
@[noinline, expect decl,
  noc "lean_nat_|l_T([^A-Za-z0-9_]|$)|l_W([^A-Za-z0-9_]|$)|l_DT([^A-Za-z0-9_]|$)|l_HALF([^A-Za-z0-9_]|$)|l_MASK([^A-Za-z0-9_]|$)" in "^stepv$"]
def stepv (v : Float32) (m : UInt32) : Float32 := v * DT + HALF + (m &&& MASK).toFloat32
@[noinline, expect decl,
  c "l_NAMES" in "^name$"]
def name (i : Nat) : Nat := NAMES[i]! + W

@[expect run, err "index out of bounds" × 3] def main (args : List String) : IO UInt32 := do
  let z := args.length
  let ts : Array Tile := (Array.range (W * 4)).map fun i => { x := i.toFloat32, y := 1.5, kind := i.toUInt32 * 7 }
  let zf := z.toFloat32
  IO.println s!"{ix zf zf} {ix (95.9 + zf) (64.0 + zf)} {ix 4.0e9 5.0e9} {ix (-3.0) (zf - 40.0)} {ix (zf / 0.0) (0.0 / (zf * 0.0))}"
  IO.println s!"{kindAt ts zf zf} {kindAt ts (2559.0 + zf) 127.0} {kindAt ts zf 128.0} {kindAt ts 4.0e9 5.0e9} {kindAt ts (0.0 / (zf * 0.0)) 70.0}"
  IO.println (firstKind z.toUInt32 42)
  IO.println s!"{mix 255 65535 (0xffffffff - z.toUInt32)} {mix z.toUInt8 7 9} {big 0xffffffff (0xffffffffffffffff - z.toUInt64)} {big z.toUInt32 5}"
  IO.println s!"{(stepv (120.0 + zf) 0xffffffff).toBits} {(stepv zf 77).toBits} {name z} {name (z + 2)} {name (z + 3)}"
  return 0
