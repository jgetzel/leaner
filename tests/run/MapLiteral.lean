import Leaner.Annot.Expect

structure Sample where
  x : Float
  y : UInt32

@[noinline] def mapZero (xs : Array Sample) : Array Nat := xs.map fun _ => 0
@[noinline] def mapOne (xs : Array Sample) : Array Nat := xs.map fun _ => 1
@[noinline] def mapSelf (xs : Array Sample) : Array Sample := xs.map id

@[expect run]
def main (args : List String) : IO Unit := do
  let xs := (Array.range (args.length + 4)).map fun n => Sample.mk (n + 1).toFloat (n + 7).toUInt32
  IO.println (mapZero xs)
  IO.println (mapOne xs)
  IO.println ((mapSelf xs).map fun p => p.y)
