import Leaner.Annot.Expect

@[noinline] def rep (n : Nat) (v : α) : Array α := Array.replicate n v
@[noinline] def toL (a : Array String) : List String := a.toList
@[noinline] def mkA (l : List String) : Array String := Array.mk l
@[noinline] def mkB (a : Array UInt8) : ByteArray := ByteArray.mk a
@[noinline] def dataB (b : ByteArray) : Array UInt8 := b.data
@[noinline] def mkF (a : Array Float) : FloatArray := FloatArray.mk a
@[noinline] def dataF (b : FloatArray) : Array Float := b.data
@[noinline] def eqB (a b : ByteArray) : Bool := a == b

@[expect run,
  variant "--runtime" "hpl" "-Z" "allow-rt",
  herr " rt .*sym=lean_(mk_array|array_mk|array_to_list|byte_array_mk|byte_array_data|float_array_mk|float_array_data|sarray_eq_cold) " under "--runtime leaner -Z allow-rt --explain" × 0]
def main (args : List String) : IO Unit := do
  let n := args.length + 5
  let s := s!"x{n}"
  let a := rep n s
  IO.println s!"{a} {a.size} {(rep 0 s).size} {rep n (n * 7)} {(rep (n * 1000) s).size}"
  let a := a.set! 1 "y"
  IO.println s!"{toL a} {toL #[]} {mkA [s, "y", s]} {(mkA []).size}"
  let b := mkB #[1, 2, n.toUInt8, 255]
  IO.println s!"{b.size} {b.get! 2} {dataB b} {dataB (b.push 7)} {(mkB #[]).size} {dataB ByteArray.empty}"
  let f := mkF #[1.5, n.toFloat, 2.25]
  IO.println s!"{f.size} {(f.get! 1).toUInt64} {(dataF f).size} {((dataF f).foldl (· + ·) 0).toUInt64} {(mkF #[]).size}"
  let bs (k : Nat) (last : UInt8) : ByteArray := mkB ((Array.range k).map (fun i => (i * 37 + n).toUInt8) |>.push last)
  IO.println s!"{[0, 1, 6, 7, 8, 15, 16, 22].map fun k => (eqB (bs k 9) (mkB (dataB (bs k 9))), eqB (bs k 9) (bs k 10), eqB (bs k 9) (bs (k + 1) 9), eqB ((bs k 9).set! 0 1) (bs k 9))} {eqB ByteArray.empty (mkB #[])}"
