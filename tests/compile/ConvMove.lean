import Leaner.Annot.Expect

structure Env where
  xs : Array UInt8
  ys : Array UInt8
  k : UInt64

inductive L where
  | nil
  | cons (b : Array UInt8) (n : UInt64) (t : L)

inductive T where
  | leaf
  | node (l : T) (b : Array UInt8) (r : T)

structure W where
  t : T
  xs : Array UInt8
  n : UInt64

@[noinline, expect decl] def grow (e : Env) : Env := { e with xs := e.xs.push 1, k := e.k + 1 }

@[noinline, expect decl] def tick (e : Env) : Env := { e with k := e.k + 1 }

@[noinline, expect decl] def bump (a : Array UInt64) : Array UInt64 := a.push 5

@[noinline, expect decl] def ints (a : Array Int) : Array Int := a.push (-3)

@[noinline, expect decl] def consL (l : L) (b : Array UInt8) : L := .cons b 7 l

@[noinline, expect decl] def mk (d : Array UInt8) : T :=
  let p := T.node .leaf d .leaf
  .node (.node .leaf d .leaf) #[] (.node p #[] p)

@[noinline, expect decl] def wt (w : W) : W := { w with xs := w.xs.push 2, n := w.n + 1 }

def sumL : L → UInt64
  | .nil => 0
  | .cons b n t => n + b.size.toUInt64 + sumL t

unsafe def addrImpl (a : @& Array UInt8) : USize := ptrAddrUnsafe a
@[implemented_by addrImpl] opaque addr (a : @& Array UInt8) : USize

def pair2 : T → Bool
  | .node (.node _ x _) _ (.node (.node _ y _) _ (.node _ z _)) => addr x == addr y && addr y == addr z
  | _ => false

def bytesT : T → Nat
  | .leaf => 0
  | .node l b r => bytesT l + b.size + bytesT r

@[expect run,
  c "hpl_s[0-9]+_unboxm\\(x_0\\)" in "fn:l_grow\\(" × 1,
  c "hpl_s[0-9]+_boxm\\(" in "fn:l_tick\\(" × 1,
  c "hpl_a[0-9]+_unboxm\\(x_0\\)" in "fn:l_bump\\(" × 1,
  c "hpl_i_unboxm\\(" in "fn:hpl_a[0-9]+_unboxm\\(" × 1,
  c "hpl_t[0-9]+_boxm\\(" in "fn:l_consL\\(" × 1,
  c "hpl_t[0-9]+_boxm\\(" in "fn:l_mk\\(" × 1,
  c "hpl_t[0-9]+_unboxm\\(x_0\\)" in "fn:l_wt\\(" × 1,
  c "hpl_t[0-9]+_unboxm\\(" in "fn:hpl_t[0-9]+_unboxm_i\\(" × 2,
  c "hpl_a[0-9]+_(box|unbox)min\\(" in "fn:hpl_s[0-9]+_(box|unbox)m\\(" × 4]
def main (args : List String) : IO Unit := do
  let k := args.length
  let b : Array UInt8 := #[1, 2, k.toUInt8]
  let e := grow { xs := b.push 4, ys := #[5, 6], k := 3 }
  IO.println s!"grow {e.xs} {e.ys} {e.k}"
  let s : Array UInt8 := #[9, k.toUInt8]
  let t := tick { xs := s, ys := s, k := 1 }
  IO.println s!"tick {t.k} shared {addr t.xs == addr t.ys}"
  IO.println s!"bump {bump #[1, 2, k.toUInt64]}"
  IO.println s!"ints {ints #[1, -2, (k : Int)]}"
  let l := (List.range 50).foldl (fun acc i => consL acc #[i.toUInt8]) L.nil
  IO.println s!"list {sumL l}"
  let m := mk #[4, k.toUInt8]
  IO.println s!"mk {pair2 m} {bytesT m}"
  let d := #[5, k.toUInt8]
  let p := T.node .leaf d .leaf
  let w := wt { t := T.node (T.node .leaf d .leaf) #[k.toUInt8] (T.node p #[] p), xs := #[1], n := 1 }
  IO.println s!"wt {pair2 w.t} {bytesT w.t} {w.xs} {w.n}"
