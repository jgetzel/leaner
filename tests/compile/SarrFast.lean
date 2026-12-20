import Leaner.Annot.Expect
@[noinline, expect decl,
  c "HplRt_(ByteArray_push|ByteArray_copySlice|FloatArray_push)" in "^bp(\\._hpl)?$",
  noc "lean_(byte_array_push|byte_array_copy_slice|float_array_push)\\(" in "^bp(\\._hpl)?$",
  c "lean_byte_array_push\\(" in "^(bp|bcs)(\\._hpl)?$" under "--runtime lean -Z disable=rtlib",
  c "lean_byte_array_copy_slice\\(" in "^(bp|bcs)(\\._hpl)?$" under "--runtime lean -Z disable=rtlib",
  noc "HplRt_" in "^(bp|bcs)(\\._hpl)?$" under "--runtime lean -Z disable=rtlib",
  cflags "-DHPL_RT_STR_CHECK" err "^rt-sarr-inplace [1-9]"]
def bp (a : ByteArray) (b : UInt8) : ByteArray := a.push b
@[noinline, expect decl,
  c "HplRt_(ByteArray_push|ByteArray_copySlice|FloatArray_push)" in "^bap(\\._hpl)?$",
  noc "lean_(byte_array_push|byte_array_copy_slice|float_array_push)\\(" in "^bap(\\._hpl)?$"]
def bap (a b : ByteArray) : ByteArray := a ++ b
@[noinline, expect decl,
  c "HplRt_(ByteArray_push|ByteArray_copySlice|FloatArray_push)" in "^bcs(\\._hpl)?$",
  noc "lean_(byte_array_push|byte_array_copy_slice|float_array_push)\\(" in "^bcs(\\._hpl)?$"]
def bcs (src : ByteArray) (so : Nat) (dest : ByteArray) (d len : Nat) (exact : Bool) : ByteArray := src.copySlice so dest d len exact
@[noinline, expect decl]
def bex (a : ByteArray) (b e : Nat) : ByteArray := a.extract b e
@[noinline, expect decl,
  c "HplRt_(ByteArray_push|ByteArray_copySlice|FloatArray_push)" in "^fp(\\._hpl)?$",
  noc "lean_(byte_array_push|byte_array_copy_slice|float_array_push)\\(" in "^fp(\\._hpl)?$"]
def fp (a : FloatArray) (x : Float) : FloatArray := a.push x

@[expect run]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let mut acc := ByteArray.empty
  let mut keep : Array ByteArray := #[]
  for i in [0:300 + z] do
    acc := bp acc (i % 251).toUInt8
    if i % 37 == 0 then keep := keep.push acc
    if i % 50 == 7 then acc := bap acc keep[keep.size - 1]!
  IO.println s!"{acc.size} {acc.toList.take 20} {acc.toList.foldl (· + ·.toNat) 0} {keep.map (·.size)}"
  let sh := keep[3]!
  let rs := #[bp sh 1, bap sh sh, bap sh ByteArray.empty, bap ByteArray.empty sh, bp ByteArray.empty 7,
    bp (ByteArray.emptyWithCapacity (100 + z)) 9, bp sh.markLinear 3, bap sh.markLinear sh, bap ByteArray.empty ByteArray.empty]
  IO.println s!"{rs.map (·.size)} {rs.map (·.toList.take 3)} {sh.size} {sh.toList.take 5} {sh == keep[3]!}"
  let src := ByteArray.mk ((List.range (40 + z)).map (·.toUInt8)).toArray
  let dst := ByteArray.mk ((List.range (20 + z)).map fun i => (200 + i).toUInt8).toArray
  let big := 2 ^ 63 + 5 + z
  for (so, d, len) in [(0, 0, 5), (3, 10, 20), (35, 18, 10), (40, 0, 3), (41, 5, 5), (0, 25, 4), (10, 20, 0), (5, 0, 100), (39, 20, 1),
      (big, 0, 3), (0, big, 3), (2, 3, big), (0, 0, 0)] do
    for exact in [true, false] do
      let r := bcs src (so + z) dst (d + z) (len + z) exact
      IO.println s!"cs {so} {d} {len} {exact} {r.size} {r.toList}"
  IO.println s!"{dst.size} {dst.toList.take 3}"
  let mut g := ByteArray.emptyWithCapacity (3 + z)
  for i in [0:60 + z] do
    g := bcs src (i % 41) g (g.size - i % 3) (i % 7) (i % 2 == 0)
  IO.println s!"g {g.size} {g.toList}"
  IO.println s!"ex {(bex src 3 9).toList} {(bex src 30 90).toList} {(bex src 9 3).toList} {(bex src 50 60).size} {(bex src 0 40) == src}"
  let mut fa := FloatArray.empty
  let mut fk : Array FloatArray := #[]
  for i in [0:200 + z] do
    fa := fp fa (i.toFloat / 3)
    if i % 41 == 0 then fk := fk.push fa
  IO.println s!"fa {fa.size} {fa.toList.take 5} {fa.toList.foldl (· + ·) 0} {fk.map (·.size)} {(fp fk[2]! 1.5).size} {fk[2]!.size} {(fp FloatArray.empty 2).toList} {(fp fk[1]!.markLinear 4).size}"
  return 0
