import Leaner.Annot.Expect

structure G where
  h : UInt64 → UInt64
  k : Nat

@[noinline] def _hpl_mkG (a : UInt64) (s : String) : G := { h := fun x => x * a + s.length.toUInt64, k := s.length }
@[noinline] def mkG (a : UInt64) (s : String) : G := { h := fun x => x * a + s.length.toUInt64 + 1, k := s.length }
@[noinline] def runG (g : G) (x : UInt64) : UInt64 := g.h (g.h x) + g.k.toUInt64

@[expect run,
  noc "hplSrc",
  c "->flat == \\(void\\*\\)hpl_l___hpl__mkG___lam__0___hpl__f2\\)",
  c "->flat == \\(void\\*\\)hpl_l_mkG___lam__0___hpl__f2\\)"]
def main (_ : List String) : IO Unit := do
  IO.println s!"{runG (_hpl_mkG 3 "ab") 5} {runG (mkG 3 "ab") 5} {runG { h := fun x => x + 7, k := 2 } 9}"
