import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure W where
  xs : Array UInt64
  fs : Array Float
  n : UInt64

@[noinline, expect decl] def bump (w : W) : W :=
  let n := w.n
  { w with xs := w.xs.map (· + n), n := n + 1 }
@[noinline, expect decl] def scale (w : W) : W := { w with fs := w.fs.map (· * 1.5) }
@[noinline, expect decl] def mix (w : W) : W := { w with n := w.n + w.xs.foldl (· + ·) 0 + (w.fs.foldl (· + ·) 0).toUInt64 }

def table : List (W → W) := [bump, scale, mix, bump]
def pairs : List (Nat × (W → W)) := [(2, bump), (1, mix)]

@[noinline, expect decl] def frame (w : W) : W := table.foldl (fun w f => f w) w
@[noinline, expect decl] def frame2 (w : W) : W := pairs.foldl (fun w p => p.2 { w with n := w.n + p.1.toUInt64 }) w

@[noinline, expect decl] def run (k steps : Nat) : UInt64 := Id.run do
  let mut w : W := { xs := Array.replicate k 1, fs := Array.replicate k 0.5, n := 3 }
  for _ in [0:steps] do
    w := frame2 (frame w)
  return w.n + w.xs.foldl (· + ·) 0 + table.length.toUInt64

@[expect flags "--runtime" "lean", run,
  herr "^callpat\tframe\tx_[0-9]*\tList.foldl._at_.frame.spec_0\tspecialised\tcopy=List.foldl._at_.frame.spec_0._hpl_cp_[0-9]*\tpattern=-;ctor1/2.0.0\\(o0=pap\\(bump/1\\), " under "--explain",
  herr "^callpat\tframe2\t" under "--explain" × 0,
  noc "lean_alloc_closure|lean_apply|lean_closure_object|hpl_s[0-9]*_box|hpl_s[0-9]*_unbox" in "^frame\\._hpl$",
  noc "List_foldl|lean_alloc_ctor|hpl_alloc_ctor" in "^frame\\._hpl$",
  c "^(x_[0-9]+) = hpl_l_bump\\(" "^(x_[0-9]+) = hpl_l_scale\\(.*\\1\\)"
    "^(x_[0-9]+) = hpl_l_mix\\(.*\\2\\)" "return hpl_l_bump\\(.*\\3\\)" in "^frame\\._hpl$" × 1,
  noc "lean_alloc_closure|(lean|hpl)_alloc_ctor" in "^run$", out "^leak 0$"]
def main (args : List String) : IO Unit := do
  let d := args.length
  IO.println s!"{run 10 5} {run 0 3}"
  IO.println s!"{run (100 + d) 20}"
  let b ← liveBlocks
  IO.println s!"{run (101 + d) 20}"
  let c ← liveBlocks
  IO.println s!"leak {(c : Int) - b}"
