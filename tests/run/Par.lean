import LeanerPar
import Std.Data.HashMap

def gen (n seed : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (((i * 7 + seed) % 13).toFloat / 8.0 - 0.5)
  return a

def sum (a : FloatArray) : Float := Id.run do
  let mut s := 0.0
  for i in [0:a.size] do
    s := s + a[i]!
  return s

@[noinline] def scale (a : FloatArray) (k : Float) : FloatArray := a.parMap (· * k)

@[noinline] def affine (a c : FloatArray) (n : Nat) : FloatArray := a.parMap fun x => x * c[0]! + c[1]! + n.toFloat

def mmRow (n : Nat) (a b : FloatArray) (i : Nat) (row : FloatArray) : FloatArray := Id.run do
  let mut c := row
  for k in [0:n] do
    let aik := a[i * n + k]!
    for j in [0:n] do
      c := c.set! j (c[j]! + aik * b[k * n + j]!)
  return c

@[noinline] def matmul (n : Nat) (a b : FloatArray) : FloatArray := (gen (n * n) 3).parRows n (mmRow n a b)

@[noinline] def ragged (a : FloatArray) (w : Nat) : FloatArray :=
  a.parRows w fun i row => if i % 2 == 0 then row.push 9.0 |>.set! 0 i.toFloat else (FloatArray.empty.push (i.toFloat + 0.5))

@[noinline] def shared (a : FloatArray) : FloatArray × FloatArray := (a, a.parMap (· + 1.0))

@[noinline] def nested (a : FloatArray) (w : Nat) : FloatArray := a.parRows w fun i row => row.parMap (· + i.toFloat)

def tbl : Array Float := #[0.25, 0.5, 0.75]

@[noinline] def lookup (a : FloatArray) : FloatArray := a.parMap fun x => x + tbl[(x * 8.0 + 4.0).toUInt64.toNat % 37]!

structure Ent where
  x : Float
  v : Float
  hp : UInt32
  deriving Inhabited

def ents (n : Nat) : Array Ent := (Array.range n).map fun i => { x := i.toFloat, v := (i % 5).toFloat - 2.0, hp := i.toUInt32 }

@[noinline] def entStep (a : Array Ent) (dt : Float) : Array Ent := a.parMap fun e => { e with x := e.x + e.v * dt, hp := e.hp + 1 }

@[noinline] def entShared (a : Array Ent) : Array Ent × Array Ent := (a, a.parMap fun e => { e with v := -e.v })

@[noinline] def entLoop (a : Array Ent) (k : Nat) : Array Ent := Id.run do
  let mut a := a
  for _ in [0:k] do
    a := a.parMap fun e => { e with x := e.x + e.v, hp := e.hp + 1 }
  return a

def fmtE (a : Array Ent) : String := s!"{a.size} {a.foldl (fun s e => s + e.x * 3.0 + e.v + e.hp.toFloat) 0.0} {(a.toList.take 3).map fun e => (e.x, e.v, e.hp)}"

structure Item where
  id : Nat
  w : Float
  tags : Array Nat
  deriving Inhabited

def mkItems (n : Nat) : Array Item := (Array.range n).map fun i => { id := i, w := (i % 7).toFloat / 4.0, tags := #[i, i * 3 % 11] }

def mkMap (n : Nat) : Std.HashMap Nat Nat := (List.range n).foldl (fun m i => m.insert i (i * i % 101)) {}

@[noinline] def frozenItems (fz : LeanerPar.Frozen (Array Item)) (a : FloatArray) : FloatArray :=
  a.parMap fun x => let it := fz.val[(x * 8.0 + 4.0).toUInt64.toNat % 37]!; x + it.w + it.tags[1]!.toFloat

@[noinline] def frozenMap (fm : LeanerPar.Frozen (Std.HashMap Nat Nat)) (a : FloatArray) : FloatArray :=
  a.parMap fun x => x + (fm.val[(x * 8.0 + 4.0).toUInt64.toNat % 41]?.getD 0).toFloat

def fmt (a : FloatArray) : String := s!"{a.size} {sum a} {a.toList.take 5}"

def mapF (a : FloatArray) (k : Float) : FloatArray := Id.run do
  let mut a := a
  for i in [0:a.size] do a := a.set! i (a[i]! * k + 1.0)
  return a

def mirror (a c : FloatArray) : FloatArray := Id.run do
  let mut a := a
  for i in [0:a.size] do a := a.set! i (a[i]! + c[c.size - 1 - i]! * 2.0)
  return a

@[noinline] def joinMaps (a b : FloatArray) (k : Float) : FloatArray × FloatArray := LeanerPar.join (mapF · k) (mapF · (k + 1.0)) a b

@[noinline] def joinRead (a b c : FloatArray) : FloatArray × FloatArray := LeanerPar.join (mirror · c) (fun y => (mirror y c).push c.size.toFloat) a b

@[noinline] def joinSame (a : FloatArray) : FloatArray × FloatArray := LeanerPar.join (mapF · 2.0) (mapF · 3.0) a a

@[noinline] def joinCap (a b : FloatArray) : FloatArray × FloatArray := LeanerPar.join (mirror · a) (mirror · a) a b

@[noinline] def joinTup (a b : FloatArray) (r : UInt32) : FloatArray × (FloatArray × UInt32) :=
  LeanerPar.join (mapF · 0.5) (fun (bs, r) => (mapF bs (r % 7).toFloat, r * 1664525 + 1013904223)) a (b, r)

@[noinline] def joinNested (a : FloatArray) : FloatArray := a.parMap fun x => let (p, q) := LeanerPar.join (· + 1.0) (· * 2.0) x (x + 0.5); p * q

@[noinline] def joinLoop (a b : FloatArray) (n : Nat) : FloatArray × FloatArray := Id.run do
  let mut p := (a, b)
  for i in [0:n] do
    p := LeanerPar.join (mapF · (i.toFloat + 0.5)) (mapF · 2.0) p.1 p.2
  return p


@[noinline] def heavy (x : Float) : Float := x * x + 1.0

structure P where
  data : FloatArray
  n : Nat

@[noinline] def joinTwoTup (x : FloatArray) : (FloatArray × Nat) × (FloatArray × Nat) :=
  LeanerPar.join (fun (a, n) => (mapF a n.toFloat, n + 1)) (fun (b, n) => (mapF b n.toFloat, n + 2)) (x, 1) (x, 2)

@[noinline] def joinStructOwn (p q : P) : P × P :=
  LeanerPar.join (fun p => { p with data := mapF p.data 2.0 }) (fun q => { q with data := mapF q.data 3.0, n := q.n + 1 }) p q

def joinRec : Nat → FloatArray → FloatArray × FloatArray → FloatArray × FloatArray
  | 0, _, p => p
  | n+1, c, (a, b) => joinRec n c (LeanerPar.join (fun x => mapF x c[0]!) (fun y => mapF y c[1]!) a b)

@[noinline] def joinHoist (a b : FloatArray) (k : Float) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => x.push (heavy k)) (fun y => y.push (heavy k + 1.0)) a b

@[noinline] def joinMerge (a b : FloatArray) (k : Float) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => x.push (if k > 3.0 then heavy k else 0.0)) (fun y => y.push (if k > 3.0 then heavy k else 0.0)) a b

@[noinline] def joinPanic (a b c : FloatArray) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => (mapF x 2.0).push c[c.size + 3]!) (fun y => (mapF y 3.0).push (c[c.size + 3]! + 1.0)) a b

inductive Kind where
  | idle
  | walk (speed : Float)
  | hurt (hp : UInt32) (src : Nat)
  deriving Inhabited

structure Mob where
  x : Float
  kind : Kind
  deriving Inhabited

def mkMobs (n seed : Nat) : Array Mob := Id.run do
  let mut a := Array.mkEmpty n
  for i in [0:n] do
    a := a.push { x := (i * seed).toFloat, kind := if i % 3 == 0 then .idle else if i % 3 == 1 then .walk (i.toFloat / 4.0) else .hurt (i.toUInt32 + 2) (i + seed) }
  return a

def stepMob (m : Mob) : Mob := match m.kind with
  | .idle => { m with kind := .walk 1.0 }
  | .walk s => { m with x := m.x + s }
  | .hurt hp src => { m with kind := if hp == 0 then .idle else .hurt (hp - 1) (src + 1) }

def stepMobs (k : Nat) (a : Array Mob) : Array Mob := Id.run do
  let mut a := a
  for _ in [0:k] do a := a.map stepMob
  return a

def fmtM (a : Array Mob) : String :=
  s!"{a.size} {a.foldl (fun s m => s + m.x + (match m.kind with | .idle => 0.0 | .walk s => s | .hurt hp n => hp.toFloat * 3.0 + n.toFloat)) 0.0}"

@[noinline] def joinMobs (n : Nat) : Array Mob × Array Mob := LeanerPar.join (stepMobs 3) (stepMobs 5) (mkMobs n 1) (mkMobs (n + 2) 2)

@[noinline] def joinMapped (n : Nat) : Array Mob × Array Mob :=
  LeanerPar.join (stepMobs 2) (stepMobs 1) ((mkMobs n 3).map stepMob) ((mkMobs n 4).map stepMob)

@[noinline] def joinFrames (n k : Nat) : Array Mob × Array Mob := Id.run do
  let mut p := (mkMobs n 5, mkMobs (n + 1) 6)
  for i in [0:k] do
    p := LeanerPar.join (stepMobs 1) (stepMobs (i % 3)) p.1 p.2
  return p

inductive Node where
  | mk (v : Float) (kids : Array Node)
  deriving Inhabited

def mkTree : Nat → Nat → Node
  | 0, s => .mk s.toFloat #[]
  | d + 1, s => .mk (d + s).toFloat #[mkTree d (s * 2), mkTree d (s * 2 + 1), .mk 0.5 #[]]

partial def moveT (k : Float) : Node → Node
  | .mk v ks => .mk (v * k + 1.0) ((ks.map (moveT k)).push (.mk k #[]))

partial def fmtT : Node → String
  | .mk v ks => s!"({v}{ks.foldl (fun s k => s ++ " " ++ fmtT k) ""})"

@[noinline] def joinTree (d : Nat) : Node × Node := LeanerPar.join (moveT 2.0) (moveT 0.5) (mkTree d 1) (mkTree (d + 1) 3)

def mkChain (n : Nat) (s : Float) : Node := Id.run do
  let mut t := Node.mk s #[]
  for i in [0:n] do t := .mk (i.toFloat + s) #[t]
  return t

def bump (k : Float) : Node → Node
  | .mk v ks => .mk (v * k) (ks.push (.mk k #[]))

def depth (t : Node) : Nat := Id.run do
  let mut t := t
  let mut d := 0
  while true do
    match t with
    | .mk _ ks => if h : 0 < ks.size then t := ks[0]; d := d + 1 else break
  return d

@[noinline] def joinChain (n : Nat) : Node × Node := LeanerPar.join (bump 2.0) (bump 3.0) (mkChain n 1.0) (mkChain (n + 1) 2.0)

def runFlat : IO Unit := do
  for n in [0, 1, 2, 3, 7, 64, 1001] do
    let a := gen n 1
    IO.println s!"scale {n}: {fmt (scale a 2.5)}"
    IO.println s!"affine {n}: {fmt (affine a (gen 2 5) n)}"
    let (x, y) := shared a
    IO.println s!"shared {n}: {fmt x} | {fmt y}"
  for n in [0, 1, 3, 5, 16] do
    IO.println s!"matmul {n}: {fmt (matmul n (gen (n * n) 1) (gen (n * n) 2))}"
  for (n, w) in [(0, 3), (10, 0), (10, 3), (12, 4), (100, 7), (5, 9)] do
    IO.println s!"ragged {n} {w}: {(ragged (gen n 4) w).toList}"
    IO.println s!"nested {n} {w}: {fmt (nested (gen n 6) w)}"
  for n in [0, 1, 2, 3, 7, 64, 1001] do
    IO.println s!"entStep {n}: {fmtE (entStep (ents n) 0.5)}"
    let (x, y) := entShared (ents n)
    IO.println s!"entShared {n}: {fmtE x} | {fmtE y}"
  for n in [0, 1, 5, 1001] do
    IO.println s!"entLoop {n}: {fmtE (entLoop (ents n) 7)}"
  IO.println s!"lookup: {fmt (lookup (gen 40 2))}"
  for n in [0, 1, 2, 7, 1001] do
    let (x, y) := joinMaps (gen n 1) (gen (n + 3) 2) 1.5
    IO.println s!"joinMaps {n}: {fmt x} | {fmt y}"
    let (x, y) := joinRead (gen n 3) (gen n 4) (gen n 5)
    IO.println s!"joinRead {n}: {fmt x} | {fmt y}"
    let a := gen n 6
    let (x, y) := joinSame a
    IO.println s!"joinSame {n}: {fmt x} | {fmt y} | {fmt a}"
    let (x, y) := joinSame (gen n 7)
    IO.println s!"joinSame' {n}: {fmt x} | {fmt y}"
    let (x, y) := joinCap (gen n 8) (gen n 9)
    IO.println s!"joinCap {n}: {fmt x} | {fmt y}"
    let (x, (y, r)) := joinTup (gen n 10) (gen n 11) 12345
    IO.println s!"joinTup {n}: {fmt x} | {fmt y} {r}"
    IO.println s!"joinNested {n}: {fmt (joinNested (gen n 12))}"
    let (x, y) := joinLoop (gen n 13) (gen n 14) 5
    IO.println s!"joinLoop {n}: {fmt x} | {fmt y}"
    let x := gen n 17
    let ((p, i), (q, j)) := joinTwoTup x
    IO.println s!"joinTwoTup {n}: {fmt p} {i} | {fmt q} {j} | {fmt x}"
    let (p, q) := joinStructOwn { data := gen n 18, n := 3 } { data := gen n 19, n := n }
    IO.println s!"joinStructOwn {n}: {fmt p.data} {p.n} | {fmt q.data} {q.n}"
    let (x, y) := joinRec 4 (gen 2 20) (gen n 21, gen n 22)
    IO.println s!"joinRec {n}: {fmt x} | {fmt y}"
    let (x, y) := joinHoist (gen n 23) (gen n 24) (n.toFloat + 0.5)
    IO.println s!"joinHoist {n}: {fmt x} | {fmt y}"
    let (x, y) := joinMerge (gen n 25) (gen n 26) n.toFloat
    IO.println s!"joinMerge {n}: {fmt x} | {fmt y}"
  let (x, y) := joinPanic (gen 3 1) (gen 4 2) (gen 2 3)
  IO.println s!"joinPanic: {fmt x} | {fmt y}"
  let fi ← LeanerPar.freeze (mkItems 37)
  let fm ← LeanerPar.freeze (mkMap 41)
  for n in [0, 1, 7, 1001] do
    IO.println s!"frozenItems {n}: {fmt (frozenItems fi (gen n 3))}"
    IO.println s!"frozenMap {n}: {fmt (frozenMap fm (gen n 5))}"

def main (args : List String) : IO Unit := do
  unless args == ["deep"] do runFlat
  for n in [0, 1, 2, 7, 300] do
    let (x, y) := joinMobs n
    IO.println s!"joinMobs {n}: {fmtM x} | {fmtM y}"
    let (x, y) := joinMapped n
    IO.println s!"joinMapped {n}: {fmtM x} | {fmtM y}"
    let (x, y) := joinFrames n 6
    IO.println s!"joinFrames {n}: {fmtM x} | {fmtM y}"
  for d in [0, 1, 4] do
    let (x, y) := joinTree d
    IO.println s!"joinTree {d}: {fmtT x} | {fmtT y}"
  for n in [0, 3, 200000] do
    let (x, y) := joinChain n
    IO.println s!"joinChain {n}: {match x with | .mk v ks => (v, ks.size)} {depth x} | {match y with | .mk v ks => (v, ks.size)} {depth y}"
