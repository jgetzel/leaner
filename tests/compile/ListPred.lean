import Leaner.Annot.Expect
structure P where
  x : Float
  v : Float

def drift (dt : Float) : List P → List P
  | [] => []
  | p :: ps => { p with x := p.x + p.v * dt } :: drift dt ps

def step (dt : Float) (ps : List P) : List P :=
  let n := ps.length
  let e := ps.isEmpty
  let h := match ps.head? with | some p => p.v | none => 0
  let l := match ps.getLast? with | some p => p.x | none => 0
  let ps := drift (dt + h * 1e-9 + l * 1e-12 + n.toFloat * 1e-15) ps
  if e then [] else ps

def run : Nat → List P → List P
  | 0, ps => ps
  | k + 1, ps => run k (step 0.01 ps)

@[expect run,
  record "clone" "step" "List.isEmpty._redArg" "cloned" "*",
  record "clone" "step" "List.lengthTR._redArg" "cloned" "*",
  record "clone" "step" "List.head?._redArg" "cloned" "*",
  record "clone" "step" "List.getLast?._redArg" "cloned" "*",
  herr "note: drift\\._hpl_trmc(\\._hpl_slots)?: x_[0-9]+: box P for a field of a constructor in Lean's layout$" under "--explain" ≤ 1,
  herr "note: (step|run|drift)[._:].*" under "--explain" except "wrapper for Lean's callers|note: drift\\._hpl_trmc(\\._hpl_slots)?: x_[0-9]+: box P for a field of a constructor in Lean's layout$" × 0]
def main : IO Unit := do
  let ps := (List.range 8).map fun i => (⟨i.toFloat, 1.0 / (i.toFloat + 1)⟩ : P)
  let ps := run 1000 ps
  IO.println (ps.foldl (fun s p => s + p.x) 0)
  IO.println (run 3 []).length
