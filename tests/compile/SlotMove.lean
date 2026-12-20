import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

inductive T where
  | leaf (n : Nat)
  | node (l : Nat) (ks : Array T)
deriving Inhabited

@[expect decl] partial def bump (d : Nat) : T → T
  | .leaf n => .leaf (n + d)
  | .node l ks => .node (l + d) (ks.map (bump (d + 1)))

@[expect emitted] partial def tsum : T → Nat
  | .leaf n => n
  | .node l ks => ks.foldl (fun s k => s + tsum k) l

def mkT : Nat → Nat → T
  | 0, s => .leaf (s * 2 ^ 70 + s)
  | d + 1, s => .node s ((Array.range 3).map fun i => mkT d (s * 3 + i))

@[expect decl] def bumpAt (xs : Array T) (i : Nat) : Array T := xs.modify i (bump 5)

@[expect decl] def shared (xs : Array T) : Nat × Nat :=
  let ys := xs.map (bump 1)
  (ys.foldl (fun s t => s + tsum t) 0, xs.foldl (fun s t => s + tsum t) 0)

def workload : IO Unit := do
  let t := mkT 6 1
  let t2 := (List.range 20).foldl (fun t _ => bump 1 t) t
  IO.println (tsum t2)
  let xs := (Array.range 10).map fun i => mkT 3 i
  let ys := (List.range 10).foldl (fun xs i => bumpAt xs i) xs
  IO.println (ys.foldl (fun s t => s + tsum t) 0)
  let zs := (List.range 10).foldl (fun xs i => bumpAt xs (i * 7)) xs
  IO.println (zs.foldl (fun s t => s + tsum t) 0)
  let (a, b) := shared xs
  IO.println s!"{a} {b}"
  let (c, d) := shared (#[t2] ++ xs)
  IO.println s!"{c} {d} {tsum t}"

@[expect flags "--runtime" "lean", run,
  out "^leak 0 0$",
  c "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" in "mapMUnsafe\\.map\\._at_\\.bump\\.spec_0\\._hpl_fast(\\._hpl)?$",
  noc "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" "…" "lean_inc(_n)?\\(\\1[,)]" in "mapMUnsafe\\.map\\._at_\\.bump\\.spec_0\\._hpl_fast(\\._hpl)?$",
  c "= hpl_u_lean_array_uset_s\\(x_[0-9]*, x_[0-9]*, " in "mapMUnsafe\\.map\\._at_\\.bump\\.spec_0\\._hpl_fast(\\._hpl)?$",
  c "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" in "mapMUnsafe\\.map\\._at_\\.bump\\.spec_0\\._hpl_slow(\\._hpl)?$",
  noc "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" "…" "lean_inc(_n)?\\(\\1[,)]" in "mapMUnsafe\\.map\\._at_\\.bump\\.spec_0\\._hpl_slow(\\._hpl)?$",
  c "= hpl_u_lean_array_uset_s\\(hpl_ensure_exclusive_array\\(x_[0-9]*\\), x_[0-9]*, " in "mapMUnsafe\\.map\\._at_\\.bump\\.spec_0\\._hpl_slow(\\._hpl)?$",
  c "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" in "mapMUnsafe\\.map\\._at_\\.shared\\.spec_0\\._hpl_fast(\\._hpl)?$",
  noc "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" "…" "lean_inc(_n)?\\(\\1[,)]" in "mapMUnsafe\\.map\\._at_\\.shared\\.spec_0\\._hpl_fast(\\._hpl)?$",
  c "= hpl_u_lean_array_uset_s\\(x_[0-9]*, x_[0-9]*, " in "mapMUnsafe\\.map\\._at_\\.shared\\.spec_0\\._hpl_fast(\\._hpl)?$",
  c "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" in "mapMUnsafe\\.map\\._at_\\.shared\\.spec_0\\._hpl_slow(\\._hpl)?$",
  noc "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" "…" "lean_inc(_n)?\\(\\1[,)]" in "mapMUnsafe\\.map\\._at_\\.shared\\.spec_0\\._hpl_slow(\\._hpl)?$",
  c "= hpl_u_lean_array_uset_s\\(hpl_ensure_exclusive_array\\(x_[0-9]*\\), x_[0-9]*, " in "mapMUnsafe\\.map\\._at_\\.shared\\.spec_0\\._hpl_slow(\\._hpl)?$",
  c "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" in "bumpAt(\\._hpl)?$",
  noc "^(x_[0-9]*) = lean_array_[uf]?get_borrowed\\(" "…" "lean_inc(_n)?\\(\\1[,)]" in "bumpAt(\\._hpl)?$",
  c "= hpl_u_lean_array_fset_s\\(hpl_ensure_exclusive_array\\(x_[0-9]*\\), x_[0-9]*, " in "bumpAt(\\._hpl)?$"]
def main : IO Unit := do
  workload
  let a ← liveBlocks
  workload
  let b ← liveBlocks
  workload
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
