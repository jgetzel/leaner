import Leaner.Annot.Fused
import Leaner.Annot.Expect
def P : Nat := 1000000007
@[noinline] def rangeSum (n : Nat) : Nat := (List.range n).foldl (fun g q => (g * 7 + q) % P) 0
@[noinline, fused, expect decl]
def callStep (xs : List Nat) (k : Nat) : Nat := (xs.map (· + k)).foldl (fun g q => g * 5 + rangeSum q) 0
@[noinline, fused, expect decl]
def scaled (xs : Array Float) (k : Float) : Array Float := xs.map (· * k)
@[noinline, fused, expect decl]
def u64s (xs : List UInt64) (k : UInt64) : List UInt64 := xs.map (· * 3 + k)
