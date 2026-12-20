import tests.compile.PinPathLib
import Leaner.Annot.Expect

@[noinline] def pinLocal (s : Store) (i : Nat) : UInt32 :=
  s.cells.getD i 0 * 3 + (s.marks.getD (i + 1) 0).toUInt32

@[noinline] def pinStep (s : Store) (i : Nat) : UInt32 :=
  if i % 64 == 0 then s.peek i else pinLocal s i

@[noinline] def pinWalk (n : Nat) (rs : IO.Ref Store × IO.Ref Store) : IO UInt32 := do
  let mut acc : UInt32 := 0
  for i in [0:n] do
    let s ← rs.1.get
    acc := acc + pinStep s (i % 4096)
    rs.2.set s
  return acc

@[expect run, hpli, exec args "5000",
  herr "^refcell\\tmain\\tx_[0-9]+\\tprivate\\tcell=Store$" under "--explain" × 2,
  herr "^refcell\\tmain\\tx_[0-9]+\\tcall\\tcallee=pinWalk[^\\t]*\\tcopy=pinWalk.*\\._hpl_pr1_2$" under "--explain",
  herr "note: .*pinWalk[^ ]*: x_[0-9]+: .*box Store" under "--explain" × 0,
  herr "note: pinStep: x_[0-9]+: unbox Store .*O\\(n\\) copy of a Lean array.*wrapper for Lean's callers" under "--explain",
  c "^(x_[0-9]+) = lean_st_ref_get\\(" "^(x_[0-9]+) = hpl_s[0-9]+_unbox_s\\(\\1\\);$" "…" "pinStep[^ (]*\\(\\2\\.f0, \\2\\.f1, " "…" "= lean_st_ref_swap\\(x_[0-9]+, \\1\\);$" in "pinWalk\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$",
  noc "hpl_[as][0-9]+_(un)?boxm?\\(" in "pinWalk.*\\._hpl_pr[0-9_]+\\._hpl_(fast|slow)$"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let s : Store := { cells := (Array.range 4096).map (·.toUInt32 * 7), marks := (Array.range 4096).map (·.toUInt8) }
  let r1 ← IO.mkRef s
  let r2 ← IO.mkRef s
  let acc ← pinWalk n (r1, r2)
  let t ← r2.get
  IO.println s!"{acc} {t.cells.size} {t.marks.size}"
