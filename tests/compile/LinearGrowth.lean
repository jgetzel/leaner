import Leaner.Annot.Expect

structure Pair where
  a : UInt64
  b : UInt64
  deriving Inhabited

@[noinline, expect emitted] def scalar (n : Nat) : Array UInt64 :=
  (Array.replicate n n.toUInt64).markLinear.push (n.toUInt64 + 1) ++ Array.replicate (2*n) 9

@[noinline, expect emitted] def planar (n : Nat) : Array Pair :=
  (Array.replicate n (Pair.mk n.toUInt64 91)).markLinear.push ⟨76, 72⟩ ++
    Array.replicate (2*n) ⟨77, 73⟩

@[noinline, expect emitted] def sum (a : Array Pair) : UInt64 :=
  a.foldl (fun s p => s + p.b) 0

@[expect run, exec env "LEAN_ABORT_ON_NONLINEAR=1",
  c "Array \\(Pair\\), planar", c "Array \\(UInt64\\), contiguous"]
def main (args : List String) : IO Unit := do
  let n := 8 + args.length
  IO.println ((scalar n).foldl (· + ·) 0)
  IO.println (sum (planar n))
