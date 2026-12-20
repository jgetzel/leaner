import Leaner.Annot.Expect
structure Pt where
  a : Nat
  b : Nat

def mixPts (ps : Array Pt) (x : Nat) : StateM UInt64 (Array Pt) := do
  let mut ps := ps
  for _ in [0:2] do
    let r ← modifyGet fun (s : UInt64) => let s := s * 6364136223846793005 + 1442695040888963407; (s >>> 33, s)
    ps := ps.swapIfInBounds (r.toNat % ps.size) (x % ps.size)
  return ps

def mixAll (ps : Array Pt) (s : UInt64) (i : Nat) : Nat → Nat
  | 0 => ((ps.extract 1 ps.size).map (fun p => p.a * 3 + p.b)).foldl (· + ·) (s % 1000).toNat
  | k + 1 => let (ps, s) := (mixPts ps ((i * 7 + 3) % 101)).run s; mixAll ps s (i + 1) k

@[expect run, exec args "20000",
  allocs +hpl "20000" ≤ 1999,
  herr "note: .*mixPts.*box UInt64 for a field of a constructor in Lean's layout" under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 1000
  IO.println (mixAll #[⟨1, 2⟩, ⟨3, 4⟩, ⟨5, 6⟩, ⟨7, n⟩] n.toUInt64 0 n)
