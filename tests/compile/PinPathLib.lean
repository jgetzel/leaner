structure Store where
  cells : Array UInt32
  marks : Array UInt8

@[noinline] def Store.peek (s : Store) (i : Nat) : UInt32 :=
  s.cells.getD i 0 + (s.marks.getD i 0).toUInt32
