import Std.Data.HashMap

inductive T where
  | leaf
  | node (l : T) (k : Nat) (v : Nat) (r : T)

def T.find? : T → Nat → Option Nat
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.find? x else if k < x then r.find? x else some v

def T.insert : T → Nat → Nat → T
  | .leaf, x, v => .node .leaf x v .leaf
  | .node l k w r, x, v => if x < k then .node (l.insert x v) k w r else if k < x then .node l k w (r.insert x v) else .node l k v r

def T.size : T → Nat
  | .leaf => 0
  | .node l _ _ r => l.size + 1 + r.size

def T.sum : T → Nat
  | .leaf => 0
  | .node l _ v r => l.sum + v + r.sum

@[noinline] def bump (t : T) (x : Nat) : T := t.insert x ((t.find? x).getD 0 + 1)

@[noinline] def hbump (h : Std.HashMap Nat Nat) (x : Nat) : Std.HashMap Nat Nat := h.insert x (h.getD x 0 + 1)

@[noinline] def moveTo (t : T) (x y : Nat) : T := t.insert y ((t.find? x).getD 0)

@[noinline] def mean (t : T) : Nat := t.sum / t.size

@[noinline] def copyTo (s t : T) (x : Nat) : T := t.insert x ((s.find? x).getD 0)

def main : IO Unit := do
  let t := (List.range 20).foldl (fun t i => bump t (i * 7 % 11)) .leaf
  let h := (List.range 20).foldl (fun h i => hbump h (i * 7 % 11)) {}
  IO.println s!"{mean (moveTo t 3 4)} {(copyTo t .leaf 3).sum} {h.fold (fun s _ c => s + c) 0}"
