module

import Leaner.Annot.Expect
public import Lean

public section

class Bounds (p : Nat) : Prop where
  pos : 0 < p

instance : Bounds 7 := ⟨by decide⟩

structure Z (p : Nat) where
  v : UInt64

def addC {p : Nat} : List (Z p) → List (Z p) → List (Z p)
  | [], r => r
  | l, [] => l
  | a :: l, b :: r => ⟨a.v + b.v⟩ :: addC l r
@[expose] def lin {p : Nat} [Bounds p] (left right : List (Z p)) : List (Z p) := match left with
  | [] => []
  | h :: t => addC (right.map fun c => ⟨h.v * c.v + p.toUInt64⟩) (⟨0⟩ :: lin t right)
@[noinline, expect emitted] def build (p n : Nat) : List (Z p) := (List.range n).map fun i => ⟨i.toUInt64 * 3 + 1⟩

@[expect run, flags "--runtime" "lean"]
def main : IO Unit := do
  let z := (← IO.getEnv "HPL_Z").map (·.length) |>.getD 0
  let xs := build 7 (4 + z)
  let e := Lean.mkNatLit (5 + z)
  let n := Lean.Name.mkStr2 "OfNat" (toString z)
  IO.println s!"{(lin xs xs).map (·.v)} {e.hash} {e} {n} {n.hash}"
