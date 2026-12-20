module

@[noinline] private def fold7 (x : UInt64) : UInt64 := x ^^^ (x >>> 7)

public section

def mix (x y : UInt64) : UInt64 × UInt64 := (x * y + (x >>> 7), (x ^^^ y) * 31)

def xorAt (acc : Array UInt64) (idx : Nat) (x y : UInt64) : Array UInt64 :=
  let (hi, lo) := mix x y
  let acc := acc.set! idx (acc[idx]! ^^^ fold7 lo)
  acc.set! (idx + 1) (acc[idx + 1]! ^^^ hi)

def rowOf {α : Type} (m : Array α) (w i : Nat) (d : α) : Array α :=
  Array.ofFn (n := w) fun k => m.getD (i * w + k) d

end
