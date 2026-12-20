import Leaner.Annot.Expect

inductive E where
  | lit (v : Nat)
  | col (depth slot : Nat)
  | bin (op : Nat) (a b : E)
  | fn (name : String) (args : Array E)
  | sub (corr : Bool)

def slotsOf : E → Nat → Array Nat × Bool
  | _, 0 => (#[], true)
  | e, fuel+1 =>
    let go (es : Array E) : Array Nat × Bool :=
      es.foldl (fun (acc, c) x => let (s, c2) := slotsOf x fuel; (acc ++ s, c || c2)) (#[], false)
    match e with
    | .lit _ => (#[], false)
    | .col 0 s => (#[s], false)
    | .col _ _ => (#[], false)
    | .bin _ a b => go #[a, b]
    | .fn _ args => go args
    | .sub corr => (#[], corr)

structure P where
  bases : Array Nat
  n : Nat

def srcOfSlot (bases : Array Nat) (slot : Nat) : Nat := bases.countP (· ≤ slot) - 1

def P.mask (p : P) (e : E) : Nat :=
  let (ss, corr) := slotsOf e 64
  if corr then (1 <<< p.n) - 1 else
  ss.foldl (fun m s => m ||| (1 <<< srcOfSlot p.bases s)) 0

def P.refs (p : P) (e : E) : Array (Nat × Nat) := (slotsOf e 64).1.filterMap fun s => if s < p.n then some (srcOfSlot p.bases s, s) else none

structure T where
  prereq : Nat
  refs : Array (Nat × Nat)
  hasSub : Bool

@[noinline, expect decl,
  c "slotsOf[_a-zA-Z0-9]*\\(" in "^base\\._hpl$" × 1,
  c "slotsOf[_a-zA-Z0-9]*\\(" in "^base\\._hpl$" under "-Z disable=cse" × 3]
def base (p : P) (c : E) : T :=
  { prereq := p.mask c, refs := p.refs c, hasSub := (slotsOf c 64).2 }

def build : Nat → Array Nat
  | 0 => #[]
  | n + 1 => (build n).push n

def h1 (n : Nat) : Array Nat := (build n).push 1
def h2 (n : Nat) : Array Nat := (build n).set! 0 7

@[noinline, expect decl, c "build[_a-zA-Z0-9]*\\(" in "^twice(\\._hpl)?$" × 2]
def twice (n : Nat) : Array Nat × Array Nat := (h1 n, h2 n)

def r1 (n : Nat) : Nat := (build n).size
def r2 (n : Nat) : Nat := (build n).foldl (· + ·) 0

@[noinline, expect decl,
  c "build[_a-zA-Z0-9]*\\(" in "^reads(\\._hpl)?$" × 1,
  c "build[_a-zA-Z0-9]*\\(" in "^reads(\\._hpl)?$" under "-Z disable=cse" × 2]
def reads (n : Nat) : Nat := r1 n * r2 n

def at1 (xs : Array Nat) (i : Nat) : Nat := xs[i]! + 1
def at2 (xs : Array Nat) (i : Nat) : Nat := xs[i]! * 2

@[noinline, expect decl]
def ats (xs : Array Nat) (i : Nat) : Nat := at1 xs i + at2 xs i

@[noinline, expect decl]
def independentEmpties (i : Nat) : UInt64 :=
  let v := (#[] : Array (UInt64 × Float)).foldl (fun (s : UInt64) p => s + p.1) 0
  v + (#[] : Array UInt64).getD i 17

@[noinline] def tick (r : IO.Ref Nat) : IO Nat := r.modifyGet fun n => (n, n + 1)

def mkE (i : Nat) : E := .bin 0 (.col 0 (i % 7)) (.fn "f" #[.col 0 (i % 3), .lit i, .col 1 2, .sub (i % 5 == 0)])

@[expect run] def main : IO Unit := do
  let p : P := { bases := #[0, 3, 6], n := 9 }
  let mut acc := 0
  for i in [0:2000] do
    let t := base p (mkE i)
    acc := acc + t.prereq + t.refs.size + (if t.hasSub then 1 else 0)
  IO.println acc
  let (a, b) := twice 5
  IO.println s!"{a} {b} {reads 6}"
  IO.println s!"{ats #[1, 2] 1} {ats #[1, 2] 5}"
  IO.println (independentEmpties acc)
  let r ← IO.mkRef 0
  let x ← tick r
  let y ← tick r
  IO.println s!"{x} {y} {← r.get}"
