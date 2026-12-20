import Leaner.Annot.Expect

structure Ent where
  x : Float32
  y : Float32
  vx : Float32
  vy : Float32
  t : Float32
  kind : UInt32
  deriving Inhabited

def BS : Float32 := 6.0
def GW : Nat := 162

def close (a b : Ent) : Bool :=
  let dx := a.x - b.x
  let dy := a.y - b.y
  dx * dx + dy * dy < BS * BS

def cellOf (e : Ent) : Nat := ((e.y / 16.0).toUInt32.toNat + 1) * GW + (e.x / 16.0).toUInt32.toNat + 1

def pairsOf (balls : Array Ent) (grid : Array (Array Nat)) (i : Nat) : Array (UInt32 × UInt32) :=
  let e := balls[i]!
  let c := cellOf e
  [0, 1, 2].foldl (fun ps dy => [0, 1, 2].foldl (fun ps dx =>
    ps ++ grid[c + dy * GW + dx - GW - 1]!.filterMap fun j => if j > i && close e balls[j]! then some (i.toUInt32, j.toUInt32) else none) ps) #[]

def findPairs (balls : Array Ent) : Array (UInt32 × UInt32) :=
  let grid := balls.size.fold (fun i _ g => g.modify (cellOf balls[i]!) (·.push i)) (Array.replicate (GW * 42) (#[] : Array Nat))
  (Array.range balls.size).flatMap (pairsOf balls grid)

@[expect run]
def main (args : List String) : IO UInt32 := do
  let k := (args[0]? >>= String.toNat?).getD 100
  let balls := (Array.range k).map fun i => { x := (i * 7 % 2000).toFloat32, y := (i * 13 % 600).toFloat32, vx := 0.0, vy := 0.0, t := 0.0, kind := 0 : Ent }
  IO.println s!"{(findPairs balls).size}"
  return 0
