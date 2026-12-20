import Leaner.Annot.Expect
structure P where
  x : Float
  y : Float

def swapAll {α β : Type} : List (α × β) → List (β × α)
  | [] => []
  | (a, b) :: r => (b, a) :: swapAll r

def firstOr {α : Type} (d : α) : List α → α
  | [] => d
  | a :: _ => a

@[expect run,
  record "clone" "main" "List.take._redArg" "cloned" "calls List.take._redArg._hpl_lib" × 1,
  herr "note: (main|List\\.mapTR[^:]*|List\\.take[^:]*): x_[0-9]+: (box|unbox) List" under "--explain" except "Lean's callers" × 0]
def main (args : List String) : IO Unit := do
  let n := (args.headD "20000").toNat!
  let fs : List Float := (List.range n).map (·.toFloat)
  let us : List UInt64 := (List.range n).map (·.toUInt64)
  let ps : List P := (List.range n).map fun i => ⟨i.toFloat, 2.0 * i.toFloat⟩
  let a := (fs.take (n / 2)).foldl (· + ·) 0.0
  let b := (us.take (n / 3)).foldl (· + ·) 0
  let c := (ps.take (n / 4)).foldl (fun s p => s + p.x * p.y) 0.0
  let d := (swapAll (fs.zip us)).foldl (fun s (u, f) => s + u.toFloat + f) 0.0
  let e := (firstOr ⟨0.0, 0.0⟩ ps).y + firstOr 0.0 fs
  IO.println s!"{a} {b} {c} {d} {e}"
