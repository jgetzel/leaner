@[extern "opaque_rt_mark_mt"] opaque markMt (id : UInt32) (f : Unit → UInt64) : IO UInt64
@[extern "opaque_rt_mark_persistent"] opaque markPersistent (id : UInt32) (f : Unit → UInt64) : IO UInt64
@[extern "opaque_rt_ref_mark_mt"] opaque refMarkMt (id : UInt32) (r : IO.Ref (Unit → UInt64)) : IO UInt64
@[extern "opaque_rt_ref_mark_persistent"] opaque refMarkPersistent (id : UInt32) (r : IO.Ref (Unit → UInt64)) : IO UInt64

structure Cell where
  name : String
  tags : Array String
  big : UInt64
  mid : UInt32
  idx : USize

structure Small where
  a : UInt32
  b : UInt32

structure Node where
  name : String
  tags : Array String

structure Tri where
  a : String
  b : Array String
  c : String

structure Outer where
  head : String
  inner : Node
  tail : Array String
  tick : UInt64

structure Big where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  i : UInt64
  name : String
  tags : Array String

inductive Tree where
  | leaf
  | node (l : Tree) (v : UInt64) (name : String) (r : Tree)

inductive Tok where
  | num (n : UInt64) (s : String)
  | pair (a b : Tok)
  | nil

structure Hold where
  head : String
  tree : Tree
  big : Big
  tick : UInt64

inductive Shape where
  | circle (r : UInt64) (label : String)
  | rect (w h : UInt64) (tags : Array String)
  | blank

@[noinline] def mkCell (k : UInt64) : Cell :=
  { name := s!"cell-{k}", tags := #[s!"a{k}", s!"b{k}"], big := k, mid := 8192, idx := 16384 }

@[noinline] def mkU64s (k : UInt64) : Array UInt64 := Id.run do
  let mut a : Array UInt64 := #[]
  for i in [0:10] do a := a.push (k + 4096 * i.toUInt64)
  return a

@[noinline] def mkFloats (k : UInt64) : Array Float := Id.run do
  let mut a : Array Float := #[]
  for i in [0:10] do a := a.push (k.toFloat + 4096.0 * i.toFloat)
  return a

@[noinline] def mkSmalls (k : UInt64) : Array Small := Id.run do
  let mut a : Array Small := #[]
  for i in [0:10] do a := a.push { a := (k + 4096 * i.toUInt64).toUInt32, b := 8192 }
  return a

@[noinline] def mkNodes (k : UInt64) : Array Node := Id.run do
  let mut a : Array Node := #[]
  for i in [0:6] do a := a.push { name := s!"n{k}-{i}", tags := #[s!"t{k}-{i}"] }
  return a

@[noinline] def mkTris (k : UInt64) : Array Tri := Id.run do
  let mut a : Array Tri := #[]
  for i in [0:6] do a := a.push { a := s!"a{k}-{i}", b := #[s!"b{k}-{i}"], c := s!"c{k}-{i}" }
  return a

@[noinline] def mkShape (k : UInt64) : Shape := .rect k 8192 #[s!"r{k}", s!"s{k}"]

@[noinline] def mkShapes (k : UInt64) : Array Shape := Id.run do
  let mut a : Array Shape := #[]
  for i in [0:6] do
    a := a.push (if i % 3 == 0 then Shape.circle (k + 4096 * i.toUInt64) s!"c{k}-{i}" else if i % 3 == 1 then Shape.rect k 8192 #[s!"r{k}-{i}"] else Shape.blank)
  return a

@[noinline] def mkOuter (k : UInt64) : Outer :=
  { head := s!"h{k}", inner := { name := s!"i{k}", tags := #[s!"j{k}"] }, tail := #[s!"t{k}"], tick := k }

@[noinline] def mkOuters (k : UInt64) : Array Outer := Id.run do
  let mut a : Array Outer := #[]
  for i in [0:5] do
    a := a.push { head := s!"h{k}-{i}", inner := { name := s!"i{k}-{i}", tags := #[s!"j{k}-{i}"] }, tail := #[s!"t{k}-{i}"], tick := k + 4096 * i.toUInt64 }
  return a

@[noinline] def mkBig (k : UInt64) : Big :=
  { a := k, b := k + 4096, c := k + 8192, d := k, e := k, f := k, g := k, h := k, i := k, name := s!"big{k}", tags := #[s!"x{k}", s!"y{k}"] }

@[noinline] def mkTree (depth : Nat) (k : UInt64) : Tree := match depth with
  | 0 => .leaf
  | depth + 1 => .node (mkTree depth (k + 4096)) k s!"t{k}" (mkTree depth (k + 8192))

@[noinline] def mkTok (k : UInt64) : Tok := .pair (.num k s!"n{k}") (.pair (.num (k + 4096) s!"m{k}") .nil)

@[noinline] def mkHold (k : UInt64) : Hold := { head := s!"h{k}", tree := mkTree 2 k, big := mkBig k, tick := k }

@[noinline] def sz (s : String) : UInt64 := s.length.toUInt64
@[noinline] def szs (a : Array String) : UInt64 := a.foldl (fun s t => s + sz t) 0

@[noinline] def dBig (b : Big) : UInt64 := b.a + b.b + b.c + b.d + b.e + b.f + b.g + b.h + b.i + sz b.name + szs b.tags
@[noinline] def dTree : Tree → UInt64
  | .leaf => 1
  | .node l v n r => dTree l + v + sz n + dTree r
@[noinline] def dTok : Tok → UInt64
  | .num n s => n + sz s
  | .pair a b => dTok a + dTok b
  | .nil => 1
@[noinline] def dHold (h : Hold) : UInt64 := sz h.head + dTree h.tree + dBig h.big + h.tick
@[noinline] def dCell (c : Cell) : UInt64 := sz c.name + szs c.tags + c.big + c.mid.toUInt64 + c.idx.toUInt64
@[noinline] def dU64s (a : Array UInt64) : UInt64 := a.foldl (· + ·) 0
@[noinline] def dFloats (a : Array Float) : UInt64 := (a.foldl (· + ·) 0.0).toUInt64
@[noinline] def dSmalls (a : Array Small) : UInt64 := a.foldl (fun s x => s + x.a.toUInt64 + x.b.toUInt64) 0
@[noinline] def dNodes (a : Array Node) : UInt64 := a.foldl (fun s x => s + sz x.name + szs x.tags) 0
@[noinline] def dTris (a : Array Tri) : UInt64 := a.foldl (fun s x => s + sz x.a + szs x.b + sz x.c) 0
@[noinline] def dShape (x : Shape) : UInt64 := match x with
  | .circle r l => r + sz l
  | .rect w h t => w + h + szs t
  | .blank => 1
@[noinline] def dShapes (a : Array Shape) : UInt64 := a.foldl (fun s x => s + dShape x) 0
@[noinline] def dOuter (o : Outer) : UInt64 := sz o.head + sz o.inner.name + szs o.inner.tags + szs o.tail + o.tick
@[noinline] def dOuters (a : Array Outer) : UInt64 := a.foldl (fun s x => s + dOuter x) 0

@[noinline] def cloBig (c : Big) : Unit → UInt64 := fun _ => dBig c
@[noinline] def cloTree (c : Tree) : Unit → UInt64 := fun _ => dTree c
@[noinline] def cloTok (c : Tok) : Unit → UInt64 := fun _ => dTok c
@[noinline] def cloHold (c : Hold) : Unit → UInt64 := fun _ => dHold c
@[noinline] def cloCell (c : Cell) : Unit → UInt64 := fun _ => dCell c
@[noinline] def cloU64s (c : Array UInt64) : Unit → UInt64 := fun _ => dU64s c
@[noinline] def cloFloats (c : Array Float) : Unit → UInt64 := fun _ => dFloats c
@[noinline] def cloSmalls (c : Array Small) : Unit → UInt64 := fun _ => dSmalls c
@[noinline] def cloNodes (c : Array Node) : Unit → UInt64 := fun _ => dNodes c
@[noinline] def cloTris (c : Array Tri) : Unit → UInt64 := fun _ => dTris c
@[noinline] def cloShape (c : Shape) : Unit → UInt64 := fun _ => dShape c
@[noinline] def cloShapes (c : Array Shape) : Unit → UInt64 := fun _ => dShapes c
@[noinline] def cloOuter (c : Outer) : Unit → UInt64 := fun _ => dOuter c
@[noinline] def cloOuters (c : Array Outer) : Unit → UInt64 := fun _ => dOuters c

abbrev Fn := Unit → UInt64

@[noinline] def bump (g : Fn) : Fn := fun u => g u + 1

@[noinline] def pBig (k : UInt64) : IO (Fn × Fn) := do let c := mkBig k; let f := cloBig c; pure (f, bump f)
@[noinline] def pTree (k : UInt64) : IO (Fn × Fn) := do let c := mkTree 3 k; let f := cloTree c; pure (f, bump f)
@[noinline] def pTok (k : UInt64) : IO (Fn × Fn) := do let c := mkTok k; let f := cloTok c; pure (f, bump f)
@[noinline] def pHold (k : UInt64) : IO (Fn × Fn) := do let c := mkHold k; let f := cloHold c; pure (f, bump f)
@[noinline] def pCell (k : UInt64) : IO (Fn × Fn) := do let c := mkCell k; let f := cloCell c; pure (f, bump f)
@[noinline] def pU64s (k : UInt64) : IO (Fn × Fn) := do let c := mkU64s k; let f := cloU64s c; pure (f, bump f)
@[noinline] def pFloats (k : UInt64) : IO (Fn × Fn) := do let c := mkFloats k; let f := cloFloats c; pure (f, bump f)
@[noinline] def pSmalls (k : UInt64) : IO (Fn × Fn) := do let c := mkSmalls k; let f := cloSmalls c; pure (f, bump f)
@[noinline] def pNodes (k : UInt64) : IO (Fn × Fn) := do let c := mkNodes k; let f := cloNodes c; pure (f, bump f)
@[noinline] def pTris (k : UInt64) : IO (Fn × Fn) := do let c := mkTris k; let f := cloTris c; pure (f, bump f)
@[noinline] def pShape (k : UInt64) : IO (Fn × Fn) := do let c := mkShape k; let f := cloShape c; pure (f, bump f)
@[noinline] def pShapes (k : UInt64) : IO (Fn × Fn) := do let c := mkShapes k; let f := cloShapes c; pure (f, bump f)
@[noinline] def pOuter (k : UInt64) : IO (Fn × Fn) := do let c := mkOuter k; let f := cloOuter c; pure (f, bump f)
@[noinline] def pOuters (k : UInt64) : IO (Fn × Fn) := do let c := mkOuters k; let f := cloOuters c; pure (f, bump f)

@[noinline] def viaTask (f : Fn) : UInt64 := (Task.spawn f).get
@[noinline] def viaThunk (f : Fn) : UInt64 := (Thunk.mk f).get

@[noinline] def viaRef (f : Fn) : IO UInt64 := do
  let r ← IO.mkRef f
  r.modify bump
  let g ← r.get
  return g ()

@[noinline] def viaRefTask (f : Fn) : IO UInt64 := do
  let r ← IO.mkRef f
  let t ← IO.asTask (r.modify bump)
  let _ ← IO.ofExcept (← IO.wait t)
  let g ← r.get
  return g ()

@[noinline] def viaThunkTask (f : Fn) : UInt64 :=
  let t := Thunk.mk f
  (Task.spawn fun _ => t.get + 1).get

@[noinline] def viaShared (f : Fn) : UInt64 :=
  let ts := (List.range 4).map fun i => Task.spawn fun _ => f () + i.toUInt64
  ts.foldl (fun s t => s + t.get) 0

@[noinline] def thunkClo (t : Thunk UInt64) : Fn := fun _ => t.get + 2

@[noinline] def viaThunkMt (id : UInt32) (f : Fn) : IO UInt64 := markMt id (thunkClo (Thunk.mk f))

@[noinline] def viaThunkDoneMt (id : UInt32) (f : Fn) : IO UInt64 := do
  let t := Thunk.mk f
  let a := t.get
  return a + (← markMt id (thunkClo t))

@[noinline] def viaRefMt (id : UInt32) (f : Fn) : IO UInt64 := do
  refMarkMt id (← IO.mkRef f)

@[noinline] def viaRefPersistent (id : UInt32) (f : Fn) : IO UInt64 := do
  refMarkPersistent id (← IO.mkRef f)

@[noinline] def taskClo (t : Task UInt64) (f : Fn) : Fn := fun u => t.get + f u

@[noinline] def viaTaskMt (id : UInt32) (f : Fn) : IO UInt64 := do
  let t := Task.spawn f
  let _ ← IO.wait t
  markMt id (taskClo t f)

@[noinline] def viaSharedMt (id : UInt32) (f g : Fn) : IO UInt64 := do
  let a ← markMt id f
  return a + g ()

@[noinline] def viaSharedPersistent (id : UInt32) (f g : Fn) : IO UInt64 := do
  let a ← markPersistent id f
  return a + g ()

def scenarios (shape : UInt32) (mk : UInt64 → IO (Fn × Fn)) (k : UInt64) : IO (Array UInt64) := do
  let id (s : UInt32) : UInt32 := shape * 16 + s
  let mut out : Array UInt64 := #[]
  out := out.push (viaTask (← mk k).1)
  out := out.push (viaThunk (← mk k).1)
  out := out.push (← viaRef (← mk k).1)
  out := out.push (← viaRefTask (← mk k).1)
  out := out.push (viaThunkTask (← mk k).1)
  out := out.push (viaShared (← mk k).1)
  out := out.push (← markMt (id 0) (← mk k).1)
  out := out.push (← markPersistent (id 1) (← mk k).1)
  out := out.push (← viaThunkMt (id 2) (← mk k).1)
  out := out.push (← viaThunkDoneMt (id 3) (← mk k).1)
  out := out.push (← viaRefMt (id 4) (← mk k).1)
  out := out.push (← viaRefPersistent (id 5) (← mk k).1)
  let (f, g) ← mk k
  out := out.push (← viaSharedMt (id 6) f g)
  let (f, g) ← mk k
  out := out.push (← viaSharedPersistent (id 7) f g)
  out := out.push (← viaTaskMt (id 8) (← mk k).1)
  return out

def main (args : List String) : IO Unit := do
  let k := 4096 * (args.length.toUInt64 + 1)
  let shapes : Array (String × (UInt64 → IO (Fn × Fn))) :=
    #[("cell", pCell), ("u64s", pU64s), ("smalls", pSmalls), ("nodes", pNodes), ("tris", pTris), ("shape", pShape), ("shapes", pShapes), ("outer", pOuter), ("outers", pOuters), ("floats", pFloats), ("big", pBig), ("tree", pTree), ("tok", pTok), ("hold", pHold)]
  for h : i in [0:shapes.size] do
    let (name, mk) := shapes[i]
    let r ← scenarios i.toUInt32 mk k
    IO.println s!"{name} {r.toList}"
