structure Store where
  front : Array UInt64
  unused : Array Float
  back : Array UInt32

structure Bundle where
  items : Store
  spare : Array UInt64

@[noinline] def extent (s : Bundle) : Nat :=
  s.items.front.size + s.items.back.size

@[noinline] def chooseSize (a b : Bundle) (first : Bool) : Nat :=
  if first then a.spare.size else b.items.front.size
