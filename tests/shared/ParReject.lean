import LeanerPar
import Leaner.Annot.Expect

structure Ent where
  x : Float
  hp : UInt32
  deriving Inhabited

@[noinline, expect fail "error\\[par\\.count\\] "] def capArray (xs : Array Nat) (a : FloatArray) : FloatArray := a.parMap fun x => x + xs[0]!.toFloat

@[noinline, expect fail "error\\[par\\.closure\\] "] def capFn (g : Float → Float) (a : FloatArray) : FloatArray := a.parMap fun x => g x + 1.0

@[noinline, expect fail "error\\[par\\.effect\\] "] def traced (a : FloatArray) : FloatArray := a.parMap fun x => dbgTrace "x" fun _ => x

@[noinline, expect fail "error\\[par\\.count\\] "] def splitCaptured (s : String) (a : FloatArray) : FloatArray := a.parMap fun x => x + (s.splitOn ",").length.toFloat

@[noinline, expect fail "error\\[par\\.count\\] "] def capEnts (xs : Array Nat) (a : Array Ent) : Array Ent := a.parMap fun e => { e with hp := e.hp + xs[0]!.toUInt32 }

@[noinline, expect fail "error\\[par\\.effect\\] "] unsafe def freezeIn (a : FloatArray) : FloatArray := a.parMap fun x => (unsafeBaseIO (LeanerPar.freeze #[x])).val[0]! + 1.0

@[noinline] def heavy (x : Float) : Float := x * x + 1.0

@[noinline, expect fail "error\\[par\\.join\\.mixed\\] "] def joinMixed (a b : FloatArray) (k : Nat) (c : FloatArray) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => if k > 3 then x.push (heavy c[k]!) else x) (fun y => if k > 3 then y.push (heavy c[k]! + 1.0) else y) a b

@[noinline, expect fail "error\\[par\\.join\\.deep\\] " "error\\[par\\.join\\.deep\\] joinDeep@[0-9]*: .*note: unique\\.shared\\.param: "] def joinDeep (a : Array (Array Float)) (b : FloatArray) : Array (Array Float) × FloatArray :=
  LeanerPar.join (fun x => x.map (·.push 1.0)) (fun y => y.push 2.0) a b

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
    a := a.push { x := (i * seed).toFloat, kind := if i % 2 == 0 then .walk 0.5 else .hurt (i.toUInt32 + 3) (i + seed) }
  return a

def stepMobs (a : Array Mob) : Array Mob := a.map fun m => match m.kind with
  | .walk s => { m with x := m.x + s }
  | k => { m with kind := k }

inductive Node where
  | mk (v : Float) (kids : Array Node)
  deriving Inhabited

def mkTree : Nat → Nat → Node
  | 0, s => .mk s.toFloat #[]
  | d + 1, s => .mk (d + s).toFloat #[mkTree d (s * 2), mkTree d (s * 2 + 1)]

partial def moveT (k : Float) : Node → Node
  | .mk v ks => .mk (v + k) (ks.map (moveT k))

@[noinline, expect fail "error\\[par\\.join\\.deep\\] " "error\\[par\\.join\\.deep\\] joinSetElem@[0-9]*: .*note: unique\\.shared\\.elem: "] def joinSetElem (n : Nat) : Array Mob × Array Mob :=
  let a := mkMobs (n + 2) 1
  let a := if h : 0 < a.size then a.set! 1 a[0] else a
  LeanerPar.join stepMobs stepMobs a (mkMobs n 2)

@[noinline, expect fail "error\\[par\\.join\\.deep\\] " "error\\[par\\.join\\.deep\\] joinSharedSub@[0-9]*: .*note: unique\\.shared\\.field: "] def joinSharedSub (d : Nat) : Node × Node :=
  match mkTree d 1 with
  | .mk v ks => LeanerPar.join (moveT 1.0) (moveT 2.0) (.mk v ks) (.mk 0.5 ks)

@[noinline, expect fail "error\\[par\\.join\\.deep\\] " "error\\[par\\.join\\.deep\\] joinSameDeep@[0-9]*: .*note: unique\\.shared\\.alias: "] def joinSameDeep (n : Nat) : Array Mob × Array Mob :=
  let a := mkMobs n 1
  LeanerPar.join stepMobs stepMobs a a

@[noinline, expect fail "error\\[par\\.join\\.deep\\] " "error\\[par\\.join\\.deep\\] joinParamDeep@[0-9]*: .*note: unique\\.shared\\.param: "] def joinParamDeep (a b : Array Mob) : Array Mob × Array Mob := LeanerPar.join stepMobs stepMobs a b

inductive Label where
  | none
  | named (s : String)
  deriving Inhabited

@[noinline] def grown (s : String) : Float := (s.push 'a').length.toFloat

@[noinline, expect fail "error\\[par\\.count\\] "] def capSum (t : Label) (a : FloatArray) : FloatArray := a.parMap fun x => match t with
  | .named s => x + grown s
  | .none => x

def mapF (a : FloatArray) (k : Float) : FloatArray := Id.run do
  let mut a := a
  for i in [0:a.size] do a := a.set! i (a[i]! * k + 1.0)
  return a

def mirror (a c : FloatArray) : FloatArray := Id.run do
  let mut a := a
  for i in [0:a.size] do a := a.set! i (a[i]! + c[c.size - 1 - i]! * 2.0)
  return a

structure W where
  xs : FloatArray
  ys : FloatArray
  k : Float

@[noinline, expect fail "error\\[par\\.count\\] "] def joinWorld (w : W) : W :=
  let (xs, ys) := LeanerPar.join (mapF · w.k) (fun ys => mirror ys w.xs) w.xs w.ys
  { w with xs, ys }

structure V where
  s : String
  k : Float

@[noinline] def grownB (s : String) : Float := (s.push 'b').length.toFloat + 1.0

@[noinline, expect fail "error\\[par\\.count\\] "] def joinStrCap (v : V) (a b : FloatArray) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => mapF x (grown (v.s.push (Char.ofNat (65 + x.size % 3))) + v.k)) (fun y => mapF y (grownB (v.s.push (Char.ofNat (70 + y.size % 3))))) a b

def main : IO Unit := pure ()
