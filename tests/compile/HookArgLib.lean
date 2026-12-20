structure S where
  a0 : List Nat := [0]
  a1 : List Nat := [1]
  a2 : List Nat := [2]
  a3 : List Nat := [3]
  a4 : List Nat := [4]
  a5 : List Nat := [5]
  a6 : List Nat := [6]
  a7 : List Nat := [7]
  a8 : List Nat := [8]
  a9 : List Nat := [9]

structure Cx where
  adts : List Nat
  inferable : Nat → Bool
  exported : Nat → Bool
  extra : Nat → List Nat := fun _ => []

structure Other where
  tag : Nat
  f : S → Bool
