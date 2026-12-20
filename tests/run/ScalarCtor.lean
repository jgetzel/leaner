import Leaner.Annot.Expect
@[noinline, expect emitted] def mk64 (n : Nat) : UInt64 := UInt64.ofBitVec (BitVec.ofNat 64 n)
@[noinline, expect emitted] def mk32 (n : Nat) : UInt32 := UInt32.ofBitVec (BitVec.ofNat 32 n)
@[noinline, expect emitted] def mk8 (n : Nat) : UInt8 := UInt8.ofBitVec (BitVec.ofNat 8 n)
@[noinline, expect emitted] def mkSz (n : Nat) : USize := USize.ofBitVec (BitVec.ofNat System.Platform.numBits n)
@[noinline, expect emitted] def checkModel (f : Float) : Bool := ((Float.ofModel f.toModel).toBits == f.toBits)

@[expect run] def main (args : List String) : IO UInt32 := do
  let z := args.length
  IO.println s!"{mk64 (2^64 - 1 + z)} {mk64 (5 + z)} {mk32 (2^32 - 1 + z)} {mk8 (255 + z)} {mkSz (7 + z)}"
  IO.println s!"{checkModel (1.5 + z.toFloat)} {checkModel (0.0/0.0 + z.toFloat)}"
  return 0
