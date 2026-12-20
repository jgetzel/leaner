import tests.run.FlatCloLib

def behaviours (c : Float32) : Array (Ent → Ent) := #[
  fun e => { e with x := e.x + e.vx * c },
  fun e => { e with y := e.y + c },
  fun e => { e with vx := e.vx * 0.5 },
  fun e => { e with x := e.x * c, y := e.y - 1.0 },
  fun e => { e with kind := e.kind + 1 },
  fun e => { e with x := e.y, y := e.x },
  fun e => { e with vx := e.vx + c * 0.25 },
  fun e => if e.x > 100.0 then { e with x := 0.0 } else e,
  fun e => { e with y := e.y * 0.75 + c },
  fun e => e]

def step (bs : Array (Ent → Ent)) (es : Array Ent) : Array Ent := es.map fun e => bs[e.kind.toNat % bs.size]! e

def sumEnts (es : Array Ent) : UInt64 := es.foldl (fun s e => s * 31 + e.x.toBits.toUInt64 + e.y.toBits.toUInt64 * 7 + e.kind.toUInt64) 0

class Op (α : Type) where
  op : α → α → α
  unit : α

instance : Inhabited (Op UInt64) := ⟨⟨(· + ·), 0⟩⟩

def insts : Array (Op UInt64) := #[⟨(· + ·), 0⟩, ⟨(· * ·), 1⟩, ⟨(· ^^^ ·), 0⟩, ⟨fun a b => a + 3 * b, 7⟩]

def mkInsts (k : UInt64) : Array (Op UInt64) := #[⟨fun a b => a + b * k, 0⟩, ⟨fun a b => a * b + k, 1⟩, ⟨fun a b => (a ^^^ b) + k, k⟩]

@[noinline] def foldOp [inst : Op α] (xs : Array α) : α := xs.foldl inst.op inst.unit

def lookup (tbl : Array UInt64) : Nat → UInt64 := fun i => tbl[i % tbl.size]! * 3 + i.toUInt64

structure Cfg where
  get : Nat → UInt64
  name : String
  deriving Inhabited

def sumCfg (c : Cfg) (n : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:n] do s := s + c.get i
  return s

structure Big where
  a : Float32
  b : Float32
  c : Float32
  d : Float32
  e : Float32
  tag : UInt32
  deriving Inhabited

def bigs (k : Float32) : Array (Big → Big) := #[
  fun g => { g with a := g.a + k, e := g.e * 0.5 },
  fun g => { g with b := g.c, c := g.b, tag := g.tag + 1 },
  fun g => if g.a > 50.0 then { g with a := 0.0, d := g.d + 1.0 } else { g with d := g.d - k }]

def sumBig (g : Big) : UInt64 := g.a.toBits.toUInt64 + g.b.toBits.toUInt64 * 3 + g.c.toBits.toUInt64 * 5 + g.d.toBits.toUInt64 * 7 + g.e.toBits.toUInt64 + g.tag.toUInt64

def stepBig (bg : Array (Big → Big)) (gs : Array Big) : Array Big := gs.map fun g => bg[g.tag.toNat % bg.size]! g

def curves (k : Float) : Array (Float → Float) := #[fun x => x * 2.0, fun x => x + k, fun x => x * x * 0.001]

def add3 (a b : UInt64) : UInt64 := a * 3 + b

def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 100
  let steps := (args[1]? >>= String.toNat?).getD 10
  let c := ((args[2]? >>= String.toNat?).getD 3).toFloat32
  let mode := (args[3]? >>= String.toNat?).getD 3
  let bs := behaviours c
  let lbs := libBehaviours c
  let mut es : Array Ent := (Array.range n).map fun i => { x := i.toFloat.toFloat32, y := 1.0, vx := 2.0, kind := (i % 13).toUInt32 }
  let mut ls := es
  let mut acc : UInt64 := 0
  let xs : Array UInt64 := (Array.range n).map (·.toUInt64)
  let cfgs : Array Cfg := #[{ get := lookup xs, name := "a" }, { get := fun i => xs[i % xs.size]! + c.toUInt64, name := "b" }]
  let dicts := mkInsts c.toUInt64
  let cs := curves c.toFloat
  let mut f : Float := 1.0
  let bg := bigs c
  let mut gs : Array Big := (Array.range n).map fun i => { a := i.toFloat.toFloat32, b := 2.0, c := 3.0, d := 4.0, e := 5.0, tag := i.toUInt32 }
  for i in [0:steps] do
    gs := stepBig bg gs
    es := step bs es
    if mode % 2 == 1 then ls := step lbs ls
    if mode / 2 % 2 == 1 then acc := acc + foldOp (inst := insts[i % insts.size]!) xs
    acc := acc + foldOp (inst := dicts[i % dicts.size]!) xs
    acc := acc + sumCfg cfgs[i % cfgs.size]! n
    f := cs[i % cs.size]! f
  let fs := [libScale 3, fun x => x + 5, lookup xs ∘ UInt64.toNat]
  let pa := partialApply add3 7
  let sp := spawnApply bs[2]! { x := 1.0, y := 2.0, vx := 3.0, kind := 4 }
  IO.println s!"{gs.foldl (fun s g => s * 17 + sumBig g) 0} {sumEnts es} {sumEnts ls} {acc} {f.toBits} {applyAll fs 11} {pa.fn 5} {sp.vx.toBits}"
  return 0
