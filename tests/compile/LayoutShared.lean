import Leaner.Annot.Expect

def build : Nat → List UInt64 → List UInt64
  | 0, acc => acc
  | n+1, acc => build n ((n.toUInt64 * 3 + 1) :: acc)

@[expect explain "clone" "List.toArrayImpl" "cloned"]
def flat (k : Nat) : Array UInt64 := (build k []).toArray

@[expect explain "clone" "List.toArrayImpl" "cloned"]
def wide (k : Nat) : Array Nat := ((List.range k).map (· * 7 + 2)).toArray

@[expect explain "clone" "List.take*" "cloned"]
def takeF (k : Nat) : List Float := ((List.range k).map (·.toFloat * 0.5)).take (k / 2)

@[expect explain "clone" "List.take*" "cloned"]
def takeS (k : Nat) : List String := ((List.range k).map toString).take (k / 2)

structure Cell where
  a : UInt64
  b : UInt32

@[expect noc "hpl_[as][0-9]*_box\\(|hpl_[as][0-9]*_unbox\\(|insertIdx_loop___redArg\\(" in "^ins64\\._hpl$"]
def ins64 (a : Array UInt64) (i : Nat) (x : UInt64) : Array UInt64 := a.insertIdxIfInBounds i x

@[expect noc "hpl_[as][0-9]*_box\\(|hpl_[as][0-9]*_unbox\\(|insertIdx_loop___redArg\\(" in "^ins32\\._hpl$"]
def ins32 (a : Array UInt32) (i : Nat) (x : UInt32) : Array UInt32 := a.insertIdxIfInBounds i x

@[expect noc "hpl_[as][0-9]*_box\\(|hpl_[as][0-9]*_unbox\\(|insertIdx_loop___redArg\\(" in "^insC\\._hpl$"]
def insC (a : Array Cell) (i : Nat) (x : Cell) : Array Cell := a.insertIdxIfInBounds i x

def sortU (xs : List UInt64) : List UInt64 := xs.mergeSort (· ≤ ·)
def sortF (xs : List Float) : List Float := xs.mergeSort (· ≤ ·)

@[expect run, record "kept-lib" "List.toArrayImpl" × 0, record "kept-lib" "List.take*" × 0,
  record "kept-lib" "*insertIdx*" × 0, record "refused" × 0, record "retry" × 0]
def main (args : List String) : IO Unit := do
  let k := (args[0]? >>= String.toNat?).getD 40
  let mut s : UInt64 := 0
  let mut t : Nat := 0
  for i in [0:k] do
    s := s * 31 + (flat (i % 16)).foldl (· + ·) 0
    t := t + (wide (i % 16)).foldl (· + ·) 0 + (takeF (i % 9)).length + ((takeS (i % 9)).map String.length).foldl (· + ·) 0
  let mut a : Array UInt64 := #[]
  let mut b : Array UInt32 := #[]
  let mut c : Array Cell := #[]
  for i in [0:k] do
    a := ins64 a (i / 2) i.toUInt64
    b := ins32 b (i / 3) i.toUInt32
    c := insC c (i / 4) ⟨i.toUInt64, i.toUInt32⟩
  let u := sortU ((List.range k).map fun i => ((i * 7919) % 101).toUInt64)
  let f := sortF ((List.range k).map fun i => ((i * 7919) % 101).toFloat)
  IO.println s!"{s} {t} {takeF 6} {takeS 7}"
  IO.println s!"{a.toList.take 5} {b.toList.take 5} {(c.map (·.a)).toList.take 5} {u.take 5} {f.take 5}"
