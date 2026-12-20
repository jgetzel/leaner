import tests.run.ElemsOpenLib
open ElemsOpenLib

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 9
  IO.println s!"{area .dot} {area (.tri n 2 3)} {area (.box n 2)} {boxArea n} {total [.dot, .tri 1 n 3, .box n n]}"
  let ds : List D := [⟨`f, [0], mk n⟩, ⟨`g, [], mk (n + 3)⟩, ⟨`h, [1], mk 2⟩]
  let na := natArrays ds
  IO.println s!"{natVars (mk n)} {[`f, `g, `h].map fun f => na.getD f []}"
  IO.println s!"{useSum3 n.toUInt32} {sum3 #[1, 2, 3, 4, n.toUInt32] 0 1 #[n.toUInt32, 2]}"
