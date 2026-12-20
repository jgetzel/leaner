inductive Tree where
  | leaf
  | node (l : Tree) (k v : UInt64) (r : Tree)

def Tree.insert : Tree → UInt64 → UInt64 → Tree
  | .leaf, k, v => .node .leaf k v .leaf
  | .node l k' v' r, k, v =>
    if k < k' then .node (l.insert k v) k' v' r
    else if k' < k then .node l k' v' (r.insert k v)
    else .node l k v r

def Tree.find (t : Tree) (k : UInt64) : UInt64 := Id.run do
  let mut t := t
  while true do
    match t with
    | .leaf => return 0
    | .node l k' v r =>
      if k < k' then t := l
      else if k' < k then t := r
      else return v
  return 0

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000000
  let t0 ← IO.monoNanosNow
  let mut x : UInt64 := 12345
  let mut t := Tree.leaf
  let mut versions : Array Tree := #[]
  for i in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    t := t.insert (x >>> 40) i.toUInt64
    if i % 1024 == 0 then versions := versions.push t
  let mut sum : UInt64 := 0
  for ver in versions do
    let mut y : UInt64 := 99
    for _ in [0:1000] do
      y := y * 6364136223846793005 + 1442695040888963407
      sum := sum + ver.find (y >>> 40)
  let t1 ← IO.monoNanosNow
  IO.println s!"{sum} {t1 - t0}"
  return 0
