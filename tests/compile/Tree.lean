import Leaner.Annot.Expect
structure V where
  x : Float32
  y : Float32

inductive Node where
  | mk (pos : V) (kids : Array Node)

instance : Inhabited Node := ⟨.mk ⟨0, 0⟩ #[]⟩

@[expect decl,
  variant "--strict"]
def mkTree : Nat → Nat → Node
  | 0, _ => .mk ⟨0, 1⟩ #[]
  | d + 1, fan => .mk ⟨(d + 1).toFloat32, 0.5⟩ ((Array.range fan).map fun i => mkTree d (fan + i % 2))

@[expect decl,
  c "(lean|hpl)_alloc_ctor\\(0, 1, 8\\)" in "^moveT\\._hpl$",
  noc "hpl_[ats][0-9]+_(box|unbox)" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.moveT\\.spec_0\\._hpl_r\\._hpl_fast$",
  c "hpl_l_moveT\\(" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.moveT\\.spec_0\\._hpl_r\\._hpl_fast$",
  c "hpl_a[0-9]*_uset_u\\(" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.moveT\\.spec_0\\._hpl_r\\._hpl_fast$" × 2]
partial def moveT (d : Float32) : Node → Node
  | .mk p ks => .mk { p with x := p.x + d } (ks.map (moveT d))

@[expect decl]
partial def sumT : Node → Float32
  | .mk p ks => ks.foldl (fun a k => a + sumT k) (p.x + p.y)

@[expect decl]
partial def count : Node → Nat
  | .mk _ ks => ks.foldl (fun a k => a + count k) 1

@[expect decl]
partial def prune (lim : Float32) : Node → Node
  | .mk p ks => .mk p ((ks.filter fun | .mk q _ => q.x < lim).map (prune lim))

@[expect decl]
def steps (d : Float32) : Nat → Node → Node
  | 0, t => t
  | n + 1, t => steps d n (moveT d t)

@[expect run]
def main : IO Unit := do
  for (depth, fan) in [(0, 0), (1, 3), (3, 2), (4, 3)] do
    let t := mkTree depth fan
    let t2 := steps 0.25 10 t
    IO.println s!"depth={depth} fan={fan} nodes={count t} sum={sumT t} moved={sumT t2} pruned={count (prune 4.0 t2)} again={sumT (moveT 1 t)}"
