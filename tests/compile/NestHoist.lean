import Leaner.Annot.Expect
structure P where
  x : Float
  y : Float
  v : Float
deriving Inhabited

@[noinline, expect decl] def pairs (ps : Array P) (n : Nat) : Array P := Id.run do
  let mut ps := ps
  for i in [0:n] do
    for j in [i+1:n] do
      let a := ps[i]!
      let b := ps[j]!
      let d := a.x - b.x + a.y * b.y
      ps := ps.set! i { a with v := a.v - d }
      ps := ps.set! j { b with v := b.v + d }
  return ps

def sumV (ps : Array P) : Float := ps.foldl (fun s p => s + p.v * 3.0 + p.x) 0.0

def mk (m : Nat) : Array P := (Array.range m).map fun k => ⟨k.toFloat * 1.5, k.toFloat / 3.0, 0.25⟩

@[expect run,
  noc "lean_is_exclusive\\(" in "pairs\\.spec_1\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl)?$",
  c "lean_is_exclusive\\(|hpl_ensure_exclusive\\(" in "pairs\\.spec_1\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+(\\._hpl)?$"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  for m in [z, 1 + z, 2 + z, 7 + z] do
    IO.println s!"excl {m} {(sumV (pairs (mk m) m)).toBits}"
    let ps := mk m
    let r := pairs ps m
    IO.println s!"shared {m} {(sumV r).toBits} {(sumV ps).toBits}"
    IO.println s!"over {m} {(sumV (pairs (mk m) (m + 1))).toBits}"
  return 0
