import Leaner.Annot

inductive T where
  | leaf
  | node (l : T) (v : UInt64) (r : T)

def T.toList : T → List UInt64
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList

def T.build : Nat → UInt64 → T
  | 0, _ => .leaf
  | n + 1, v => .node (T.build n (2 * v)) v (T.build n (2 * v + 1))

@[noinline] def spineShared (incAll bumpCopy : List UInt64 → List UInt64) (mirror : T → T) (dropFirst : List (Array Nat) → List (Array Nat)) (seed : UInt64) : IO Unit := do
  let xs : List UInt64 := [1, 2, 3]
  let ys := 0 :: xs.tail
  IO.println s!"{incAll xs} {xs} {incAll ys} {ys}"
  IO.println s!"{bumpCopy ys} {ys} {bumpCopy (List.range 1000 |>.map (·.toUInt64)) |>.foldl (· + ·) 0}"
  let t := T.build 3 seed
  let m := mirror t
  IO.println s!"{t.toList} {m.toList} {(mirror (copy m)).toList} {m.toList}"
  let a := #[1, 2]
  IO.println s!"{dropFirst [a, a, #[3], a]} {a}"
