import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

inductive T where
  | leaf
  | node (l r : T) (w : UInt32)

@[expect decl] def build : Nat → UInt32 → T
  | 0, _ => .leaf
  | d + 1, w => .node (build d (2 * w)) (build d (2 * w + 1)) w

@[expect decl] def sum : T → UInt64
  | .leaf => 0
  | .node l r w => sum l + sum r + w.toUInt64

structure S where
  t : T
  keep : Array T
  acc : UInt64

@[expect decl] def step (f : Nat) (s : S) : S :=
  let acc := s.acc + sum s.t
  if f % 4 == 0 && f < 40 then
    let keep := match s.t with | .node l _ _ => s.keep.push l | .leaf => s.keep
    let keep := if keep.size > 3 then #[] else keep
    { t := build 8 (f.toUInt32 + 2), keep, acc }
  else { s with acc }

def run (seed : UInt32) (frames : Nat) : S := Id.run do
  let mut s : S := { t := build 8 seed, keep := #[], acc := 0 }
  for f in [0:frames] do s := step f s
  return s

def workload (seed : UInt32) : UInt64 :=
  let s := run seed 400
  s.acc + s.keep.foldl (fun a t => a + sum t) 0 + s.keep.size.toUInt64

@[expect flags "--runtime" "lean", run,
  flags "--defer-free" "step=64",
  out "^leak 0 0$",
  c "hpl_drain\\(64\\);" in "^step\\._hpl$" × 1,
  c "hpl_dec_defer\\(x",
  variant "--decl main --decl build --decl sum --decl step",
  out "^leak 0 0$" under "--decl main --decl build --decl sum --decl step" × 1,
  c "= l_step___hpl__fast\\(" under "--decl main --decl build --decl sum --decl step",
  variant "!--runtime lean --decl step --decl build --decl sum --defer-free step=0" ignoring "^leak",
  out "^leak 0 0$" under "!--runtime lean --decl step --decl build --decl sum --defer-free step=0" × 0]
def main (args : List String) : IO UInt32 := do
  let seed := 7 + args.length.toUInt32
  IO.println s!"checksum {workload seed}"
  let a ← liveBlocks
  IO.println s!"checksum {workload (seed + 1)}"
  let b ← liveBlocks
  IO.println s!"checksum {workload (seed + 2)}"
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  return 0
