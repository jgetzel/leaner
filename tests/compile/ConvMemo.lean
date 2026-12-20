import Leaner.Annot.Expect

structure Cell where
  a : UInt32
  b : UInt8
  c : UInt64
  deriving Inhabited

structure Two where
  x : Array UInt8
  y : Array UInt8

structure Mixed where
  x : Array UInt8
  y : Array UInt32
  k : UInt64

inductive Tree where
  | leaf
  | node (l : Tree) (b : Array UInt8) (r : Tree)

@[noinline, expect decl] def bytes (a : Array UInt8) (i : Nat) : Array UInt8 := a.set! i (a[i]! + 1)

@[noinline, expect decl] def cells (a : Array Cell) (c : Cell) : Array Cell := a.push { c with a := c.a + 1 }

@[noinline, expect decl] def mixed (m : Mixed) : Mixed := { m with x := m.x.push 1, k := m.k + m.y.size.toUInt64 }

@[noinline, expect decl] def swap2 (t : Two) : Two := { x := t.y, y := t.x }

@[noinline, expect decl] def nest (a : Array (Array UInt8)) : Array (Array UInt8) := a.push #[7]

@[noinline, expect decl] def dag (n : Nat) (b : Array UInt8) (acc : Tree) : Tree :=
  match n with
  | 0 => acc
  | k + 1 => dag k b (.node acc b acc)

@[noinline, expect decl] def wrap (t : Tree) (b : Array UInt8) : Tree := .node t b t

unsafe def addrImpl (a : @& Array UInt8) : USize := ptrAddrUnsafe a
@[implemented_by addrImpl] opaque addr (a : @& Array UInt8) : USize

unsafe def taddrImpl (t : @& Tree) : USize := ptrAddrUnsafe t
@[implemented_by taddrImpl] opaque taddr (t : @& Tree) : USize

def distinct (xs : List USize) : Nat := xs.eraseDups.length

def spine : Tree → List Tree
  | .leaf => []
  | t@(.node l _ _) => t :: spine l

def report (t : Tree) : String :=
  let ns := spine t
  let same := ns.all fun | .node l _ r => taddr l == taddr r | .leaf => true
  s!"depth {ns.length} same {same} bytes {distinct (ns.filterMap fun | .node _ b _ => some (addr b) | .leaf => none)}"

@[expect run,
  c "hpl_cv_enter\\(\\)" in "fn:hpl_t[0-9]+_(box|unbox)\\(" × 2,
  c "hpl_cv_find\\(" in "^_hpl_from_lean\\.[0-9]+$" × 1,
  c "hpl_cv_find\\(" in "^_hpl_to_lean\\.[0-9]+$" × 1,
  c "hpl_cv_drop\\(" in "^_hpl_(from|to)_lean\\.[0-9]+$" × 2,
  c "hpl_cv_get\\(" in "fn:hpl_a[0-9]+_(box|unbox)in\\(" × 4,
  c "hpl_cv_enter\\(\\)" in "fn:hpl_s[0-9]+_(box|unbox)m?\\(" × 3,
  noc "hpl_cv_" in "fn:hpl_a[0-9]+_(box|unbox)m?\\("]
def main (args : List String) : IO Unit := do
  let k := args.length
  let b : Array UInt8 := #[1, 2, 3, k.toUInt8]
  IO.println s!"bytes {bytes b 1} cells {(cells #[⟨1, 2, 3⟩] ⟨4, 5, 6⟩).size} mixed {(mixed { x := b, y := #[1, 2], k := 3 }).k}"
  let t := swap2 { x := b, y := b }
  IO.println s!"two {addr t.x == addr t.y}"
  let bs := (List.range 100).toArray.map fun i => #[i.toUInt8, k.toUInt8]
  let a := nest (bs ++ bs)
  IO.println s!"nest {a.size} {distinct (a.toList.map addr)}"
  IO.println (report (dag 20 b .leaf))
  let ld := (List.range 20).foldl (fun acc _ => Tree.node acc b acc) Tree.leaf
  IO.println (report (wrap ld #[9, k.toUInt8]))
  let ts := (List.range 8).map fun i => Task.spawn fun _ => report (wrap ld #[i.toUInt8])
  for t in ts do IO.println t.get
