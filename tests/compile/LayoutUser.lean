import Leaner.Annot.Expect
structure P where
  x : Float
  y : Float

structure Q where
  a : UInt64
  b : UInt64

def foldIdx {α : Type} (d : α) (f : Float → α → Float) (xs : Array α) : Nat → Float → Float
  | 0, s => s
  | i+1, s => foldIdx d f xs i (f s (xs.getD i d))

def lastOr {α : Type} (d : α) : List α → α
  | [] => d
  | [a] => a
  | _ :: r => lastOr d r

@[expect run,
  record "clone" "main" "lastOr._redArg" "cloned" "calls lastOr._redArg._hpl_lib.k*, lastOr._redArg._hpl_lib.k*",
  record "clone" "main" "foldIdx._redArg" "cloned" "calls foldIdx._redArg._hpl_lib.k*, foldIdx._redArg._hpl_lib.k*",
  herr "note: main: x_[0-9]+: box .* for an argument of `(lastOr|foldIdx)" under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let n := (args.headD "2000").toNat!
  let ps : Array P := (Array.range n).map fun i => ⟨i.toFloat, 2.0 * i.toFloat⟩
  let qs : Array Q := (Array.range n).map fun i => ⟨i.toUInt64, 3 * i.toUInt64⟩
  let a := foldIdx ⟨0.0, 0.0⟩ (fun s p => s + p.x * p.y) ps n 0.0
  let b := foldIdx ⟨0, 0⟩ (fun s q => s + (q.a + q.b).toFloat) qs n 0.0
  let c := (lastOr ⟨0.0, 0.0⟩ ps.toList).y + (lastOr ⟨0, 0⟩ qs.toList).b.toFloat
  IO.println s!"{a} {b} {c}"
