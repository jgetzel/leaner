import Leaner.Annot.Expect
structure P where
  x : Float
  v : Float
  k : UInt32
  deriving Inhabited

structure Q where
  a : UInt64
  b : UInt8

def mk (n : Nat) : Array P := (Array.range n).map fun i => { x := i.toFloat, v := 0.5, k := i.toUInt32 }
def sumP (ps : Array P) : Float := ps.foldl (fun a p => a + p.x + p.v * 2.0 + p.k.toFloat) 0

@[noinline, expect decl] def stepE (ps : Array P) : Array P := ps.map fun p => { p with x := p.x + p.v, k := p.k + 1 }
@[noinline, expect decl] def stepS (ps : Array P) : Float × Float := (sumP (stepE ps), sumP ps)
@[noinline, expect decl] def toQ (ps : Array P) : Array Q := ps.map fun p => { a := p.k.toUInt64 * 3, b := p.k.toUInt8 }
@[noinline] def sumQ (qs : Array Q) : UInt64 := qs.foldl (fun s q => s + q.a + q.b.toUInt64) 0
@[noinline, expect decl] def scale (ps : Array P) (f : Float) (tbl : Array Nat) : Array P :=
  ps.map fun p => { p with x := p.x * f + (tbl.size.toFloat), k := p.k + tbl[0]!.toUInt32 }
@[noinline, expect decl] def words (xs : Array UInt64) : Array UInt64 := xs.map (· * 3 + 1)
@[noinline, expect decl] def cells (ps : Array P) : Array Nat := ps.map fun p => min 31 (p.x / 2.0).toUInt64.toNat * 32 + p.k.toNat
@[noinline, expect decl] def big (ps : Array P) (sh : Nat) : Array Nat := ps.map fun p => (p.k.toNat + 1) <<< sh
@[noinline, expect decl] def names (ps : Array P) (pre : String) : Array String := ps.map fun p => pre ++ toString p.k
@[noinline, expect decl] def cellSum (ps : Array P) : Nat × Float := ((cells ps).foldl (· + ·) 0, sumP ps)
@[noinline, expect decl] def fromNat (n : Nat) (rows : Array ByteArray) : Array P :=
  (Array.range n).map fun i => { x := i.toFloat, v := 0.5, k := ((rows[i / 4]?.bind (·[i % 4]?)).getD 32).toUInt32 }
@[noinline, expect decl] def fromRows (n : Nat) (ss : Array String) : Array P × Nat :=
  let rows := ss.map (·.toUTF8)
  let ch (i : Nat) : UInt8 := (rows[i / 4]?.bind (·[i % 4]?)).getD 32
  let cells := Array.range n
  (cells.map fun i => { x := i.toFloat, v := 0.5, k := (ch i).toUInt32 }, (cells.filter (ch · == 99)).size)
def kAt (tiles : Array P) (x y : Float) : UInt32 :=
  if x < 0.0 || x >= 64.0 then 1 else if y < 0.0 then 0 else (tiles[(y / 2.0).toUInt32.toNat * 3 + (x / 2.0).toUInt32.toNat]?.map (·.k)).getD 0
def odd (tiles : Array P) (x y : Float) : Bool := kAt tiles x y % 2 == 1
def look (tiles : Array P) (p : P) : P :=
  if p.k == 5 then p else
  let nx := p.x + p.v * 0.5
  let ahead := if p.v > 0.0 then nx + 3.0 else nx
  if odd tiles ahead (p.x + 1.0) || !odd tiles ahead (p.x + 4.0) then { p with v := -p.v } else { p with x := nx }
@[noinline, expect decl] def lookAll (tiles ps : Array P) : Array P := ps.map (look tiles)
def far (tiles : Array P) (p : P) : P :=
  let a := p.x + p.v * 0.5
  let s :=
    (if odd tiles (a + 1.0) (p.x + 1.0) then 1.5 else 0.25) +
    (if odd tiles (a + 2.0) (p.x + 2.0) then 2.5 else 0.25) +
    (if odd tiles (a + 3.0) (p.x + 3.0) then 3.5 else 0.25) +
    (if odd tiles (a + 4.0) (p.x + 4.0) then 4.5 else 0.25) +
    (if odd tiles (a + 5.0) (p.x + 0.0) then 5.5 else 0.25) +
    (if odd tiles (a + 6.0) (p.x + 1.0) then 6.5 else 0.25) +
    (if odd tiles (a + 7.0) (p.x + 2.0) then 7.5 else 0.25) +
    (if odd tiles (a + 8.0) (p.x + 3.0) then 8.5 else 0.25) +
    (if odd tiles (a + 9.0) (p.x + 4.0) then 9.5 else 0.25) +
    (if odd tiles (a + 10.0) (p.x + 0.0) then 10.5 else 0.25) +
    (if odd tiles (a + 11.0) (p.x + 1.0) then 11.5 else 0.25) +
    (if odd tiles (a + 12.0) (p.x + 2.0) then 12.5 else 0.25) +
    (if odd tiles (a + 13.0) (p.x + 3.0) then 13.5 else 0.25) +
    (if odd tiles (a + 14.0) (p.x + 4.0) then 14.5 else 0.25) +
    (if odd tiles (a + 15.0) (p.x + 0.0) then 15.5 else 0.25) +
    (if odd tiles (a + 16.0) (p.x + 1.0) then 16.5 else 0.25) +
    (if odd tiles (a + 17.0) (p.x + 2.0) then 17.5 else 0.25) +
    (if odd tiles (a + 18.0) (p.x + 3.0) then 18.5 else 0.25) +
    (if odd tiles (a + 19.0) (p.x + 4.0) then 19.5 else 0.25) +
    (if odd tiles (a + 20.0) (p.x + 0.0) then 20.5 else 0.25)
  { p with x := a + s }
@[noinline, expect decl] def farAll (tiles ps : Array P) : Array P := ps.map (far tiles)
def roll : StateM UInt32 UInt32 := modifyGet fun r => let r := r * 1664525 + 1013904223; (r, r)
@[noinline, expect decl] def stRoll (ps : Array P) (r0 : UInt32) : Array P × UInt32 :=
  (ps.mapM (m := StateM UInt32) fun e => do
    let r ← roll
    return if e.k % 3 == 1 then { e with x := e.x + (r % 8).toFloat } else { x := 1.0, v := 2.0, k := r % 16 }).run r0
@[noinline, expect decl] def stBoth (ps : Array P) : Float × UInt32 × Float := let (a, r) := stRoll ps 7; (sumP a, r, sumP ps)
@[noinline, expect decl] def stNat (ps : Array P) (s0 : Nat) : Array P × Nat :=
  (ps.mapM (m := StateM Nat) fun e => modifyGet fun s => ({ e with k := e.k + (s % 5).toUInt32 }, s * 3 + e.k.toNat)).run s0
@[noinline, expect decl] def stQ (ps : Array P) (r0 : UInt32) : Array Q × UInt32 :=
  (ps.mapM (m := StateM UInt32) fun e => do let r ← roll; return { a := e.k.toUInt64 + r.toUInt64, b := r.toUInt8 }).run r0
structure W where
  tiles : Array P
  balls : Array P
  rng : UInt32
  n : Nat
@[noinline, expect decl] def stW (w : W) : W :=
  let (balls, rng) := (w.balls.mapM (m := StateM UInt32) fun e => do
    let r ← roll
    return if e.k % 3 == 1 then look w.tiles e else { x := 1.0, v := 2.0, k := r % 16 }).run w.rng
  { w with balls := balls, rng := rng }
@[noinline, expect decl] def stWBoth (w : W) : Float × UInt32 × Float × Float := let v := stW w; (sumP v.balls, v.rng, sumP w.balls, sumP v.tiles)
@[noinline, expect decl] def stR (w : W) : W := Id.run do
  let mut bs := w.balls
  for i in [0:bs.size] do
    bs := bs.set! i (look w.tiles bs[i]!)
  return { w with balls := bs }
@[noinline, expect decl] def stRBoth (w : W) : Float × Float × Float := let v := stR w; (sumP v.balls, sumP w.balls, sumP v.tiles)
def mid (t : Array P) (e : P) (r : UInt32) : P :=
  let a := e.x * 1.5 + e.v * 0.25
  let b := if a > 3.0 then a - 1.0 else a + 2.0
  let c := if e.k % 5 == 2 then b * e.x else b - e.v
  let d := (t.getD (e.k % 7).toNat e).x
  let k := (e.k ^^^ (r <<< 3)) + (r >>> 2)
  if c > d then { x := c - d, v := b, k := k } else if k % 2 == 0 then { e with x := d, k := k + 1 } else { x := a, v := c + d, k := r }
@[noinline, expect decl] def stMid (ps t : Array P) (r0 : UInt32) : Array P × UInt32 :=
  (ps.mapM (m := StateM UInt32) fun e => do let r ← roll; return mid t e r).run r0
@[noinline, expect decl] def stMidBoth (ps : Array P) : Float × UInt32 × Float := let (a, r) := stMid ps ps 9; (sumP a, r, sumP ps)
def edge (t : Array P) (x : Float) : Bool := (t.getD (x.toUInt32 % 7).toNat default).x > x * 0.5 || x < 0.0
def wide (t : Array P) (e : P) (r : UInt32) : P :=
  let x := if edge t e.x then e.x - e.v else e.x + e.v
  let v := if edge t (x + 1.0) then -e.v else e.v
  if edge t (x * 2.0) then { x, v := v * 0.5, k := r } else if edge t (v - x) then { e with x := v } else mid t { e with x, v } r
@[noinline, expect decl] def stWide (ps t : Array P) (r0 : UInt32) : Array P × UInt32 :=
  (ps.mapM (m := StateM UInt32) fun e => do let r ← roll; return wide t e r).run r0
@[noinline, expect decl] def bad (ps : Array P) (i : Nat) : Array P := ps.map fun p => if p.k.toNat == i then (#[p])[5]! else p
@[noinline, expect decl] def emptyLit (c : UInt64) : Array UInt64 × Float :=
  ((#[] : Array UInt64).push c, ((#[] : Array Float).map (· * 250.0)).foldl (· + ·) 0)
structure E3 where
  a : Nat
  s : String
  c : Nat
@[noinline, expect decl] def sharedEmpty (r : IO.Ref (Array E3)) (i : Nat) (k : UInt64) : IO UInt64 := do
  r.set ((#[] : Array E3).reverse.swapIfInBounds i 0)
  return ((#[] : Array UInt64).map (fun lv => (#[7, 734291046546, 9] : Array UInt64)[lv.toNat % 4]!)).foldl (· + ·) k
@[noinline, expect decl] def peeled (_unused : String) : Nat × Nat :=
  let l1 := (((#[9218868437227405312, 45298232233731279] : Array UInt64).map (fun lv => lv.toNat % 100)).filter (· % 2 != 1)).toList
  let v0 : UInt64 := (((#[17952928264044159528, (l1.length + l1.foldl (· + ·) 0).toUInt64] : Array UInt64).filter (fun lv => lv % 9223372036854775809 != 0)).map (· * 9223372036854775808)).foldl (· + ·) 0
  let l2 := (((#[v0, v0] : Array UInt64).map (fun lv => lv.toNat % 100)).filter (· % ((4607182418800017408 <<< v0).toNat % 4 + 2) != 1)).toList
  (#[(787, 1180591620717411303424 + 93), (611, 704), (978, 916)] : Array (Nat × Nat))[((l2.length + l2.foldl (· + ·) 0).toUInt64 % 8).toNat]!

@[expect run,
  noc "hpl_a[0-9]+_(box|unbox)" in "stepE\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "words\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "toQ\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "cells\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "big\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "names\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "fromNat\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "fromRows\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "stRoll\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "stNat\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)" in "stQ\\._hpl$",
  c "hpl_a[0-9]+_uset\\(.*~\\(uint64_t\\)0x",
  c "hpl_a[0-9]+_push_u\\(" in "Array\\.mapMUnsafe\\.map\\._at_\\.toQ\\.spec_[0-9]+\\._hpl_m$",
  c "^/\\* Array \\(P\\)," "^static inline void (hpl_a[0-9]+)_wr\\(" "…"
    "^/\\* hpl: fromNat\\._hpl \\*/$" "…"
    "^return ((hpl_l_Array_ofFn_go_[A-Za-z0-9_]+___hpl__fuse__[0-9]+)___hpl__f[0-9a-f]+)(___hpl_in_[A-Za-z0-9_]+___hpl_u)\\(" "…"
    "^static lean_object\\* \\2\\4\\(" "…"
    "return (\\3___hpl__fast___hpl__f[0-9a-f]+\\4)\\(" "…"
    "^static lean_object\\* \\5\\(" "…"
    "^x_[0-9]+ = \\1_push_u\\(",
  c "hpl_a[0-9]+_push_u\\(" in "Array\\.mapMUnsafe\\.map\\._at_.*fromRows(\\.spec_[0-9]+)+\\._hpl_m$",
  c "^/\\* Array \\(P\\)," "^static inline void (hpl_a[0-9]+)_wr\\(" "…"
    "^/\\* hpl: mk\\._hpl \\*/$" "…"
    "^return ((hpl_l_Array_ofFn_go_[A-Za-z0-9_]+___hpl__fuse__[0-9]+)___hpl__f[0-9a-f]+)(___hpl_in_[A-Za-z0-9_]+___hpl_u)\\(" "…"
    "^static lean_object\\* \\2\\4\\(" "…"
    "return (\\3___hpl__fast___hpl__f[0-9a-f]+\\4)\\(" "…"
    "^static lean_object\\* \\5\\(" "…"
    "^x_[0-9]+ = \\1_push_u\\(",
  c "^(x_[0-9]+) = .*\\(uint64_t\\)lean_unbox\\(" "^x_[0-9]+ = hpl_a[0-9]+_push_u\\(x_[0-9]+, \\1\\);$"
    in "^List\\.forIn'\\.loop\\._at_\\.main\\.spec_[0-9]+\\._redArg\\._hpl$",
  c "hpl_u_lean_array_push\\(" in "Array\\.mapMUnsafe\\.map\\._at_\\.big\\.spec_[0-9]+\\._hpl_m$",
  c "hpl_u_lean_array_push\\(" in "Array\\.mapMUnsafe\\.map\\._at_\\.cells\\.spec_[0-9]+\\._hpl_m$",
  c "hpl_u_lean_array_push\\(" in "Array\\.mapMUnsafe\\.map\\._at_\\.names\\.spec_[0-9]+\\._hpl_m$",
  c "^x_[0-9]+ = (l_[A-Za-z0-9_]*Array_mapMUnsafe_map[A-Za-z0-9_]*peeled(_spec__[0-9]+)+___hpl__m___hpl__fuse__[0-9]+___hpl__lb__[0-9]+(___hpl_u)?)\\(" "…"
    "^(static|LEAN_EXPORT) lean_object\\* \\1\\(" "…"
    "hpl_lbf_fin\\(" "…" "hpl_lbf_link\\(" × 2,
  noc "lean_(mk_empty_array|array_push)" in "Array\\.mapMUnsafe\\.map\\._at_.*peeled(\\.spec_[0-9]+)+\\._hpl_m\\._hpl_fuse_[0-9]+\\._hpl_lb_[0-9]+$",
  c "hpl_l_far\\(x_0, " in "farAll\\.spec_0\\._hpl_r\\._hpl_(fast|slow)(\\._hpl)?$" × 2,
  noc "hpl_(a|t|s)[0-9]+_(box|unbox)" in "lookAll(\\._hpl|\\.spec_0\\._hpl_r(\\._hpl_fast|\\._hpl_slow)?)$",
  noc "hpl_(a|t|s)[0-9]+_(box|unbox)" in "farAll(\\._hpl|\\.spec_0\\._hpl_r(\\._hpl_fast|\\._hpl_slow)?)$",
  c "hpl_a[0-9]+_(uset|push)" in "stRoll\\.spec_0\\._hpl_r(\\._hpl_fast|\\._hpl_slow)?(\\._hpl)?$",
  noc "hpl_(a|t|s)[0-9]+_(box|unbox)" in "stRoll\\.spec_0\\._hpl_r(\\._hpl_fast|\\._hpl_slow)?(\\._hpl)?$",
  c "hpl_a[0-9]+_(uset|push)" in "stNat\\.spec_0\\._hpl_r(\\._hpl_fast|\\._hpl_slow)?(\\._hpl)?$",
  noc "hpl_(a|t|s)[0-9]+_(box|unbox)" in "stNat\\.spec_0\\._hpl_r(\\._hpl_fast|\\._hpl_slow)?(\\._hpl)?$",
  c "hpl_a[0-9]+_(uset|push)" in "stQ\\.spec_0\\._hpl_m(\\._hpl_fast|\\._hpl_slow)?(\\._hpl)?$",
  noc "hpl_(a|t|s)[0-9]+_(box|unbox)" in "stQ\\.spec_0\\._hpl_m(\\._hpl_fast|\\._hpl_slow)?(\\._hpl)?$",
  c "stW_spec__0___hpl__r___hpl__pa\\(" in "stW\\._hpl$",
  noc "lean_inc" in "stW\\._hpl$",
  c "stR_spec__0___redArg(___hpl__r)?___hpl__pa___hpl__t\\(" in "stR\\._hpl$",
  c "lean_inc" in "stR\\._hpl$" ≤ 1,
  c "lean_is_exclusive\\(" in "stW\\.spec_0\\._hpl_r\\._hpl_pa$",
  c "hpl_a[0-9]+_uset_u\\(" in "stW\\.spec_0\\._hpl_r\\._hpl_pa\\._hpl_fast$",
  noc "hpl_a[0-9]+_uset\\(|lean_is_exclusive" in "stW\\.spec_0\\._hpl_r\\._hpl_pa\\._hpl_fast$",
  noc "hpl_l_mid" in "stMid\\.spec_0\\._hpl_r\\._hpl_fast$",
  noc "hpl_l_(wide|mid|edge)" in "stWide\\.spec_0\\._hpl_r\\._hpl_fast$"]
def main : IO Unit := do
  IO.println s!"emptyLit {emptyLit 3} peeled {peeled "x"}"
  let r ← IO.mkRef #[]
  IO.println s!"sharedEmpty {← sharedEmpty r 1 2} {(← r.get).size}"
  for n in [0, 1, 7, 100] do
    let ps := mk n
    IO.println s!"{n}: exclusive {sumP (stepE (mk n))} shared {stepS ps} again {sumP (stepE ps)} {sumP ps}"
    IO.println s!"{n}: toQ {sumQ (toQ ps)} scale {sumP (scale ps 1.5 #[4, 5])} words {(words ((Array.range n).map (·.toUInt64))).foldl (· + ·) 0}"
    IO.println s!"{n}: cells {cells ps} {cellSum ps} big {(big ps 70).foldl (· + ·) 0} names {names ps "k"} {(names (mk n) "").size} toQ again {sumQ (toQ (mk n))}"
    IO.println s!"{n}: fromNat {sumP (fromNat n #["ab".toUTF8, "cdef".toUTF8])} fromRows {let (ps, c) := fromRows n #["ab", "cdef"]; (sumP ps, c)} lookAll {sumP (lookAll ps (mk n))} {sumP (lookAll (mk 3) ps)} farAll {sumP (farAll ps (mk n))} {sumP (farAll (mk 3) ps)}"
    IO.println s!"{n}: stRoll {let (a, r) := stRoll (mk n) 3; (sumP a, r)} shared {stBoth ps} {sumP ps} stNat {let (a, s) := stNat ps (2 ^ 60); (sumP a, s)} stQ {let (q, r) := stQ ps 5; (sumQ q, r)}"
    IO.println s!"{n}: stMid {let (a, r) := stMid (mk n) (mk 5) 11; (sumP a, r)} shared {stMidBoth ps} {sumP ps}"
    IO.println s!"{n}: stWide {let (a, r) := stWide (mk n) (mk 5) 11; (sumP a, r)} {let (a, r) := stWide ps ps 4; (sumP a, r)} {sumP ps}"
    IO.println s!"{n}: stW {let w := stW { tiles := mk 9, balls := mk n, rng := 3, n := 2 ^ 70 }; (sumP w.balls, w.rng, sumP w.tiles, w.n)} shared {stWBoth { tiles := ps, balls := ps, rng := 5, n }} {sumP ps}"
    IO.println s!"{n}: stR {let w := stR { tiles := mk 9, balls := mk n, rng := 3, n := 2 ^ 70 }; (sumP w.balls, w.rng, sumP w.tiles, w.n)} shared {stRBoth { tiles := ps, balls := ps, rng := 5, n }} {sumP ps}"
  IO.println s!"bad {sumP (bad (mk 4) 2)} {sumP (bad (mk 4) 9)}"
