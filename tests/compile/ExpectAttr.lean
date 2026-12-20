import Leaner.Annot.Expect

def step (x : UInt64) : UInt64 := x * 3 + 1

@[inline] def bump (x : UInt64) : UInt64 := x + 7

def twice (x : UInt64) : UInt64 := step (step x)

@[expect alloc 0, conv 0, lean_call 0, miss 0]
partial def sumLoop (i n acc : UInt64) : UInt64 :=
  if i < n then sumLoop (i + 1) n (acc + twice i + bump i) else acc

inductive Words where
  | nil
  | cons (word : UInt64) (rest : Words)

def Words.length : Words → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

@[noinline, expect alloc 1] partial def cons (i n : UInt64) (acc : Words) : Words :=
  if i < n then cons (i + 1) n (.cons i acc) else acc

def main (args : List String) : IO Unit :=
  let n := args.length.toUInt64
  IO.println s!"{sumLoop n (n + 10) 0} {(cons n (n + 10) .nil).length}"
