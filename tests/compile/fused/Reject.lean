import Leaner.Annot.Fused
import Leaner.Annot.Expect
@[noinline, fused, expect decl, refuse "fuse.kept" "exitsPanic" at "4:*" says "*(fuse.early-exit)"]
def exitsPanic (xs : List Nat) (t : Array Nat) : Bool := (xs.map (fun i => t[i]!)).all (· != 20)
@[noinline, fused, expect decl, refuse "fuse.kept" "usedTwice" says "*(fuse.the-list-is-used-otherwise)"]
def usedTwice (xs : List Nat) (k : Nat) : Nat × Nat := let ys := xs.map (· + k); (ys.foldl (· + ·) 0, ys.length)
@[inline, fused, expect refuse "fuse.gone" "inl"]
def inl (n : Nat) : Nat := n + 1
@[noinline, expect decl]
def useInl (n : Nat) : Nat := inl n * 2

def main (args : List String) : IO Unit :=
  let n := args.length
  IO.println s!"{exitsPanic (List.range (n + 5)) (Array.range (n + 30))} {usedTwice (List.range (n + 4)) n} {useInl n}"
