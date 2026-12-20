inductive Kind where
  | player
  | enemy (hp : UInt32) (target : UInt32)
  | bullet (ttl : Float32)
  | pickup (item : UInt8)
  deriving Inhabited, Repr

structure E1 where
  x : Float32
  y : Float32
  kind : Kind
  deriving Inhabited, Repr

structure E2 where
  x : Float32
  target : Option UInt32
  deriving Inhabited, Repr

structure ES where
  x : UInt32
  name : Option String
  deriving Inhabited, Repr

def mk1 (i : Nat) : E1 :=
  { x := i.toFloat32, y := 0.5, kind := match i % 4 with | 0 => .player | 1 => .enemy 3 i.toUInt32 | 2 => .bullet 0.25 | _ => .pickup 199 }

def step1 (e : E1) : E1 :=
  let e := { e with x := e.x + 1.0 }
  match e.kind with
  | .player => e
  | .enemy hp t => { e with kind := if hp > 0 then .enemy (hp - 1) t else .player }
  | .bullet ttl => if ttl <= 0.0 then { e with kind := .pickup 1 } else { e with kind := .bullet (ttl - 0.125) }
  | .pickup i => { e with kind := if i > 200 then .bullet 1.0 else .pickup (i + 1) }

def code : Kind → UInt32
  | .player => 1 | .enemy hp t => 100 + hp * 7 + t | .bullet ttl => 1000 + (ttl * 8.0).toUInt32 | .pickup i => 2000 + i.toUInt32

def sum1 (es : Array E1) : UInt32 := es.foldl (fun a e => a * 31 + code e.kind + e.x.toUInt32) 7

def step2 (es : Array E2) (e : E2) : E2 :=
  match e.target with
  | none => e
  | some t => match es[t.toNat]? with
    | none => { e with target := none }
    | some o => { e with x := e.x + o.x, target := if o.target.isNone then none else some (t / 2) }

def sum2 (es : Array E2) : UInt32 := es.foldl (fun a e => a * 31 + e.x.toUInt32 + (e.target.map (· + 5)).getD 3) 11

def run1 (n steps : Nat) : UInt32 := Id.run do
  let mut s := (Array.range n).map mk1
  for _ in [0:steps] do
    s := s.map step1
  return sum1 s

def edit1 (n : Nat) : UInt32 × UInt32 × Nat := Id.run do
  let s := (Array.range n).map mk1
  let old := s
  let mut t := s.set! 1 { x := 9.0, y := 1.0, kind := .bullet 2.0 }
  t := t.modify 2 step1
  t := t.push (mk1 3) |>.push (mk1 5)
  t := t.pop
  t := t.swapIfInBounds 0 (t.size - 1)
  t := t.set! (n + 50) default
  let e := t[n + 99]!
  let f := t[3]!
  return (sum1 t + code e.kind + code f.kind, sum1 old, t.size)

def run2 (n steps : Nat) : UInt32 := Id.run do
  let mut s := (Array.range n).map fun i => ({ x := i.toFloat32, target := if i % 3 == 0 then none else some (i / 2).toUInt32 } : E2)
  for _ in [0:steps] do
    s := s.map (step2 s)
  return sum2 s

def edit2 (n : Nat) : UInt32 := Id.run do
  let mut s : Array E2 := #[]
  for i in [0:n] do
    s := s.push { x := i.toFloat32, target := if i % 2 == 0 then some i.toUInt32 else none }
  let old := s
  s := s.set! 0 { x := 1.5, target := some 77 }
  s := s.reverse
  return sum2 s + sum2 old + sum2 (old ++ s)

def runS (n : Nat) : UInt32 := Id.run do
  let mut s : Array ES := #[]
  for i in [0:n] do
    s := s.push { x := i.toUInt32, name := if i % 2 == 0 then some s!"e{i}" else none }
  let old := s
  s := s.map fun e => { e with name := e.name.map (· ++ "!"), x := e.x + 1 }
  return s.foldl (fun a e => a + e.x + ((e.name.map String.length).getD 0).toUInt32) 0 + old.foldl (fun a e => a + e.x) 0

def frames (n : Nat) : IO UInt32 := do
  let _ ← IO.monoNanosNow
  let mut s := (Array.range n).map mk1
  for _ in [0:10] do
    let _ ← IO.monoNanosNow
    s := s.map step1
    let _ ← IO.monoNanosNow
  let mut t := (Array.range n).map fun i => ({ x := i.toFloat32, target := if i % 3 == 0 then none else some (i / 2).toUInt32 } : E2)
  for _ in [0:10] do
    let _ ← IO.monoNanosNow
    t := t.map (step2 t)
    let _ ← IO.monoNanosNow
  return sum1 s + sum2 t

def show1 : IO Unit := IO.println (repr ((Array.range 6).map fun i => step1 (mk1 i)))

def main : IO Unit := do
  IO.println s!"frames {← frames 1000}"
  show1
  IO.println s!"run1 {run1 1000 40} {run1 0 3} {run1 7 300}"
  IO.println s!"edit1 {edit1 10} {edit1 1}"
  IO.println s!"run2 {run2 1000 40} {run2 1 5}"
  IO.println s!"edit2 {edit2 50} {edit2 0}"
  IO.println s!"runS {runS 100}"
