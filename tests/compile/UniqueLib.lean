@[noinline] def uniqueShared (scale : FloatArray → USize → Float → FloatArray) (squares : Array UInt64 → USize → USize → Array UInt64)
    (pushLen : ByteArray → UInt8 → USize) (bumped : Array Nat → Array Nat) : IO Unit := do
  let a : FloatArray := ⟨#[1.0, 2.0, 3.0]⟩
  let b := scale a 0 2.0
  IO.println s!"{a.data} {b.data}"
  IO.println (scale ⟨(Array.range 1000).map (·.toFloat)⟩ 0 0.5).data[999]!
  let s := squares #[7] 0 5
  IO.println s!"{s} {squares s 0 3} {s}"
  let bs : ByteArray := ⟨#[1, 2]⟩
  IO.println s!"{pushLen bs 3} {pushLen ⟨#[]⟩ 4} {bs}"
  let xs := #[5, 6]
  IO.println s!"{bumped xs} {xs} {bumped #[]}"
