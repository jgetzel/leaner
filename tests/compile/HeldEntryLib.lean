structure D where
  name : String
  utys : List (Nat × String)
  uret : Option String
  extra : Array (UInt64 × UInt64) := #[]
  f0 : List Nat := [0]
  f1 : List Nat := [1]
  f2 : List Nat := [2]
  f3 : List Nat := [3]
  f4 : List Nat := [4]
  f5 : List Nat := [5]
  f6 : List Nat := [6]
  f7 : List Nat := [7]
  f8 : List Nat := [8]
  f9 : List Nat := [9]
  f10 : List Nat := [10]
  f11 : List Nat := [11]
  f12 : List Nat := [12]
  f13 : List Nat := [13]
  f14 : List Nat := [14]
  f15 : List Nat := [15]
  f16 : List Nat := [16]
  f17 : List Nat := [17]
  f18 : List Nat := [18]
  f19 : List Nat := [19]
  f20 : List Nat := [20]
  f21 : List Nat := [21]
  f22 : List Nat := [22]
  f23 : List Nat := [23]
  f24 : List Nat := [24]
  f25 : List Nat := [25]
  deriving Inhabited

def dropSome (d : D) : D :=
  { d with utys := d.utys.filter (·.1 % 3 != 0), uret := d.uret.filter (·.length > 3), extra := d.extra.map fun (a, b) => (b, a + 1) }
