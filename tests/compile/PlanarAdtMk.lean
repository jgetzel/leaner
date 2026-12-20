import tests.compile.PlanarAdtLib

def PlanarAdtMk.mk (n : Nat) : H := .mk (.cat #[.mk (.lit 9) ⟨none, none⟩ #[7], .mk (.cls ((List.range n).toArray.map fun i => (i.toUInt32 * 2, i.toUInt32 * 2 + 1))) ⟨some 1, some 1⟩ #[8]]) ⟨none, none⟩ #[9]

def PlanarAdtMk.leaf (n : Nat) : H := .mk (.cls ((List.range n).toArray.map fun i => (i.toUInt32 * 2, i.toUInt32 * 2 + 1))) ⟨some 1, some 1⟩ #[8]
