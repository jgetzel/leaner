def plantedStaged (n : Nat) : Nat → Nat :=
  let t := (List.range n).foldl (· + ·) 0
  fun a => a + t

def plantedAlias (n : Nat) : Nat → Nat :=
  let m := n
  fun a => a + m

def plantedExplicit (n a : Nat) : Nat :=
  let t := (List.range n).foldl (· + ·) 0
  a + t
