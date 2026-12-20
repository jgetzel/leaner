import Leaner.Annot.Expect

def sq (n : Nat) : Nat := n * n
@[expect run,
  noc "^res = initialize_",
  noc "^res = (runtime_)?initialize_" under "--runtime leaner -Z allow-rt",
  smaller 3 4]
def main : IO Unit := IO.println s!"{sq 7} {(List.range 5).map sq}"
