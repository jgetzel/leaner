module

public import Gear.Dedup
public import Std.Data.TreeMap.Basic
public import Hpl.Front.IR.ClosureAbi
public import Hpl.Front.IR.ImagePlan
import Hpl.Front.IR.Names
import Hpl.Front.PrimSym
open Gear (dedup)

public section

namespace Hpl.Interp

inductive Val where
  | int (n : UInt64)
  | f64 (x : Float)
  | f32 (x : Float32)
  | iw (v : Int)
  | box (n : Nat)
  | ref (a : Nat)
  | struct (fs : Array Val)
  | sum (tag : Nat) (fs : Array Val)
  deriving Inhabited

inductive Obj where
  | ctor (tag : Nat) (objs : Array Val) (data : ByteArray)
  | nat (n : Nat)
  | bigint (n : Int)
  | str (s : String)
  | arr (xs : Array Val)
  | sarr (elem : Ty) (xs : Array Val)
  | clo (fn : Lean.Name) (arity : Nat) (args : Array Val)
  | mref (v : Val)
  deriving Inhabited

structure Cell where
  obj : Obj
  rc : Nat := 1
  persistent : Bool := false
  freed : Bool := false
  deriving Inhabited

inductive Err where
  | fuel
  | refused (what : String)
  | bug (what : String)
  deriving Inhabited

def Err.str : Err → String
  | .fuel => "out of fuel"
  | .refused w => s!"refused: {w}"
  | .bug w => s!"bug: {w}"

structure St where
  heap : Array Cell := #[]
  refWrites : List (Nat × Std.TreeMap Nat Val) := []
  steps : Nat := 1000000
  panics : Array String := #[]
  out : String := ""
  consts : Std.HashMap Lean.Name Val := {}
  strided : Std.HashSet String := {}
  sums : Std.HashSet String := {}
  caps : Nat → Nat := fun _ => 0
  words : Std.HashMap UInt64 UInt64 := {}
  codes : Array Lean.Name := #[]
  deriving Inhabited

abbrev M := StateT St (Except Err)

def bug (s : String) : M α := throw (.bug s)
def refuse (s : String) : M α := throw (.refused s)

def Obj.cost : Obj → Nat
  | .ctor _ os d => 1 + os.size + d.size / 8
  | .nat n => 1 + n.log2 / 64
  | .bigint n => 1 + n.natAbs.log2 / 64
  | .str s => 1 + s.utf8ByteSize / 8
  | .arr xs | .sarr _ xs | .clo _ _ xs => 1 + xs.size
  | .mref _ => 1

def room (w : Nat) : M Unit := do
  if (← get).steps < w then throw .fuel

def alloc (o : Obj) (persistent := false) : M Val := do
  if (← get).steps < o.cost then throw .fuel
  modifyGet fun st => (.ref st.heap.size, { st with steps := st.steps - o.cost, heap := st.heap.push { obj := o, persistent } })

def cell (a : Nat) : M Cell := do
  let some c := (← get).heap[a]? | bug s!"dangling reference #{a}"
  if c.freed then bug s!"use of a released object #{a} (a missing inc or an extra dec)"
  return c

def getObj : Val → M Obj
  | .ref a => return (← cell a).obj
  | .box n => bug s!"object expected, got the tagged scalar {n}"
  | _ => bug "object expected, got a scalar"

def setObj (a : Nat) (o : Obj) : M Unit := do
  let c ← cell a
  if let .mref v := c.obj then
    modify fun st => { st with refWrites := st.refWrites.map fun (base, old) =>
      (base, if a < base then old.insertIfNew a v else old) }
  modify fun st => { st with heap := st.heap.set! a { c with obj := o } }

def Val.refs : Val → List Nat
  | .ref a => [a]
  | .struct fs | .sum _ fs => fs.toList.flatMap Val.refs
  | _ => []

theorem Val.refs_ref (a : Nat) : Val.refs (.ref a) = [a] := by simp [Val.refs]
theorem Val.refs_struct (fs : Array Val) : Val.refs (.struct fs) = fs.toList.flatMap Val.refs := by simp [Val.refs]
theorem Val.refs_sum (t : Nat) (fs : Array Val) : Val.refs (.sum t fs) = fs.toList.flatMap Val.refs := by simp [Val.refs]

def Obj.children : Obj → List Val
  | .ctor _ os _ | .arr os | .clo _ _ os => os.toList
  | .sarr _ xs => xs.toList
  | .mref v => [v]
  | _ => []

def incRef (a : Nat) (n : Nat) : M Unit := do
  let c ← cell a
  unless c.persistent do modify fun st => { st with heap := st.heap.set! a { c with rc := c.rc + n } }

def incVal (v : Val) (n : Nat := 1) : M Unit := v.refs.forM (incRef · n)

def decRefs (fuel : Nat) (work : List Nat) : M Unit := do
  match fuel, work with
  | _, [] => return
  | 0, _ => throw .fuel
  | fuel + 1, a :: rest =>
    let c ← cell a
    if c.persistent then return ← decRefs fuel rest
    if c.rc > 1 then
      modify fun st => { st with heap := st.heap.set! a { c with rc := c.rc - 1 } }
      decRefs fuel rest
    else
      modify fun st => { st with heap := st.heap.set! a { c with rc := 0, freed := true } }
      decRefs fuel (c.obj.children.flatMap Val.refs ++ rest)

def decVal (v : Val) : M Unit := decRefs (2 ^ 63) v.refs

def exclusive (a : Nat) : M Bool := do
  let c ← cell a
  return c.rc == 1 && !c.persistent

def mask (t : Ty) (n : UInt64) : UInt64 :=
  match t with
  | .bool | .u8 => n &&& 0xFF | .u16 => n &&& 0xFFFF | .u32 => n &&& 0xFFFFFFFF | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => n

def rdBytes (b : ByteArray) (off n : Nat) : M UInt64 := do
  unless off + n ≤ b.size do bug s!"scalar read at byte {off}+{n} of a {b.size}-byte scalar area"
  return (List.range n).foldl (fun acc i => acc ||| ((b.get! (off + i)).toUInt64 <<< (8 * i).toUInt64)) 0

def wrBytes (b : ByteArray) (off n : Nat) (v : UInt64) : M ByteArray := do
  unless off + n ≤ b.size do bug s!"scalar write at byte {off}+{n} of a {b.size}-byte scalar area"
  return (List.range n).foldl (fun b i => b.set! (off + i) ((v >>> (8 * i).toUInt64).toUInt8)) b

def scalarBits : Val → M UInt64
  | .int n => return n
  | .f64 x => return x.toBits
  | .f32 x => return x.toBits.toUInt64
  | _ => bug "scalar expected"

def ofBits (t : Ty) (b : UInt64) : Val :=
  match t with
  | .f64 => .f64 (Float.ofBits b)
  | .f32 => .f32 (Float32.ofBits b.toUInt32)
  | t@(.bool ..) | t@(.u8 ..) | t@(.u16 ..) | t@(.u32 ..) | t@(.u64 ..) | t@(.usize ..) | t@(.obj ..) | t@(.int ..) | t@(.struct ..) | t@(.arr ..) | t@(.adt ..) | t@(.sum ..) | t@(.u128 ..) => .int (mask t b)

def readScalar (data : ByteArray) (off : Nat) (t : Ty) : M Val := do
  let .struct _ { fields := fs, .. } := t | return ofBits t (← rdBytes data off t.bytes)
  let some (_, _, p) := t.placedOn? .lp64 {} | bug s!"no layout for {t.show}"
  let os := p.offsets
  let mut out := #[]
  for f in fs, o in os do
    out := out.push (← readScalar data (off + o) f.2)
  return .struct out

def writeScalar (data : ByteArray) (off : Nat) (t : Ty) (v : Val) : M ByteArray := do
  let .struct _ { fields := fs, .. } := t | wrBytes data off t.bytes (← scalarBits v)
  let .struct vs := v | bug "struct value expected"
  let some (_, _, p) := t.placedOn? .lp64 {} | bug s!"no layout for {t.show}"
  let os := p.offsets
  let mut data := data
  for q in fs.zip vs.toList, o in os do
    data ← writeScalar data (off + o) q.1.2 q.2
  return data

def slotOff (nobjs : Nat) : Slot → Option (Nat × Ty)
  | .usize i => some ((i - nobjs) * 8, .usize)
  | .scalar w off t => some ((w - nobjs) * 8 + off, t)
  | .obj _ => none

def gatherV (objs : Array Val) (data : ByteArray) (nobjs : Nat) (f : Rec.Field) : M Val := do
  let mut m : Std.HashMap (List Nat) Val := {}
  for l in f.leaves do
    let v ← match l.slot with
      | .obj i => pure (objs.getD i (.box 0))
      | s => match slotOff nobjs s with
        | some (off, t) => readScalar data off t
        | none => bug "slot"
    m := m.insert l.path v
  for (p, pt) in f.prefixes.reverse do
    m := m.insert p (.struct ((List.range pt.fieldCount).map fun i => m.getD (p ++ [i]) (.box 0)).toArray)
  return m.getD [] (.box 0)

def pickV (v : Val) : List Nat → M Val
  | [] => pure v
  | i :: p => do
    let .struct vs := v | bug "struct value expected"
    let some w := vs[i]? | bug s!"no field {i} in a struct value"
    pickV w p

def boxScalar (t : Ty) (v : Val) (persistent := false) : M Val := do
  match t with
  | .bool | .u8 | .u16 | .u32 => match v with
    | .int n => return .box n.toNat
    | _ => bug "box: integer expected"
  | .u64 | .usize | .f64 => alloc (.ctor 0 #[] (← wrBytes (ByteArray.mk (Array.replicate 8 0)) 0 8 (← scalarBits v))) persistent
  | .f32 => alloc (.ctor 0 #[] (← wrBytes (ByteArray.mk (Array.replicate 4 0)) 0 4 (← scalarBits v))) persistent
  | t@(.obj ..) | t@(.int ..) | t@(.struct ..) | t@(.arr ..) | t@(.adt ..) | t@(.sum ..) | t@(.u128 ..) => bug s!"box of a non-scalar {t.show}"

def unboxScalar (t : Ty) (v : Val) : M Val := do
  match t, v with
  | .bool, .box n | .u8, .box n | .u16, .box n | .u32, .box n => return .int (mask t n.toUInt64)
  | .u64, _ | .usize, _ | .f64, _ | .f32, _ =>
    match ← getObj v with
    | .ctor 0 os data => if os.isEmpty then readScalar data 0 t else bug s!"unbox {t.show}: not a box"
    | _ => bug s!"unbox {t.show}: not a box"
  | t@(.bool ..), _ | t@(.u8 ..), _ | t@(.u16 ..), _ | t@(.u32 ..), _ | t@(.obj ..), _ | t@(.int ..), _ | t@(.struct ..), _ | t@(.arr ..), _ | t@(.adt ..), _ | t@(.sum ..), _ | t@(.u128 ..), _ => bug s!"unbox {t.show} of {match v with | .ref _ => "an object" | _ => "a scalar"}"

def natVal : Val → M Nat
  | .box n => return n
  | v => do match ← getObj v with
    | .nat n => if n < 2 ^ 63 then bug s!"a Nat object holds {n}, below 2^63 (the model's Nat representation)" else return n
    | _ => bug "Nat expected"

def inBound (v : Val) (b : Nat) : Bool :=
  match v with
  | .box n => n ≤ b
  | .int n => n.toNat ≤ b
  | .ref _ => 2 ^ 63 ≤ b
  | _ => false

def canonNat (v : Val) (n : Nat) : Bool :=
  match v with
  | .box _ => n < 2 ^ 63
  | _ => 2 ^ 63 ≤ n

def mkNat (n : Nat) : M Val := if n < 2 ^ 63 then return .box n else alloc (.nat n)

def wideVal (n : Nat) : Val := .struct #[.int n.toUInt64, .int (n >>> 64).toUInt64]

inductive WArg where
  | word (a : UInt64)
  | wide (n : Nat)
  | other

def wArg : Val → WArg
  | .int a => .word a
  | .struct fs => match fs.toList with
    | [.int lo, .int hi] => .wide (hi.toNat * 2 ^ 64 + lo.toNat)
    | _ => .other
  | _ => .other

def wideCore (op : WideOp) (as : List WArg) : Except String Val :=
  let w (r : Nat) : Except String Val :=
    if r < 2 ^ 128 then .ok (wideVal r) else .error s!"wide {reprStr op}: {r} is not below 2^128 (Hpl.Narrow proved it)"
  let bool (c : Bool) : Except String Val := .ok (.int (if c then 1 else 0))
  let big (b : Nat) : Except String Val := .error s!"wide {reprStr op}: the divisor {b} is not below 2^64 (Hpl.Narrow proved it)"
  match op, as with
  | .const k, [] => w k
  | .ofWord, [.word a] => .ok (wideVal a.toNat)
  | .toWord ty, [.wide a] => .ok (.int (mask ty a.toUInt64))
  | .add, [.wide a, .wide b] => w (a + b)
  | .mul, [.wide a, .wide b] => w (a * b)
  | .sub, [.wide a, .wide b] => w (a - b)
  | .div, [.wide a, .wide b] => if b < 2 ^ 64 then w (a / b) else big b
  | .mod, [.wide a, .wide b] => if b < 2 ^ 64 then w (a % b) else big b
  | .shr, [.wide a, .wide b] => w (if b < 128 then a >>> b else 0)
  | .shl, [.wide a, .wide b] =>
    if a = 0 then w 0 else if b < 128 then w (a <<< b) else .error s!"wide shl: {a} <<< {b} is not below 2^128 (Hpl.Narrow proved it)"
  | .lt, [.wide a, .wide b] => bool (decide (a < b))
  | .le, [.wide a, .wide b] => bool (decide (a ≤ b))
  | .eq, [.wide a, .wide b] => bool (a == b)
  | _, _ => .error s!"wide {reprStr op} of {as.length} operands not of its kinds"

inductive OV where
  | int (n : UInt64)
  | f64 (bits : UInt64)
  | f32 (bits : UInt32)
  | box (n : Nat)
  | bint (n : Int)
  | ctor (tag : Nat) (objs : List OV) (data : List UInt8)
  | nat (n : Nat)
  | str (s : String)
  | arr (xs : List OV)
  | sarr (elem : String) (xs : List OV)
  | clo (fn : String) (arity : Nat) (args : List OV)
  | struct (fs : List OV)
  | sum (tag : Nat) (fs : List OV)
  | mref (v : OV)
  deriving BEq, Inhabited, Repr

def OV.render : OV → String
  | .int n => toString n
  | .f64 b => s!"f64:{b}"
  | .f32 b => s!"f32:{b}"
  | .box n => s!"#{n}"
  | .bint n => s!"int:{n}"
  | .ctor t os d => s!"(ctor {t}{String.join (os.map (" " ++ ·.render))}{if d.isEmpty then "" else s!" [{",".intercalate (d.map toString)}]"})"
  | .nat n => s!"nat:{n}"
  | .str s => s!"{repr s}"
  | .arr xs => s!"#[{", ".intercalate (xs.map OV.render)}]"
  | .sarr e xs => s!"{e}#[{", ".intercalate (xs.map OV.render)}]"
  | .clo f a xs => s!"(fun {f}/{a}{String.join (xs.map (" " ++ ·.render))})"
  | .struct fs => s!"⟨{", ".intercalate (fs.map OV.render)}⟩"
  | .sum t fs => s!"(sum {t}{String.join (fs.map (" " ++ ·.render))})"
  | .mref v => s!"(ref {v.render})"

def observe (fuel : Nat) (v : Val) : M OV := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let st ← get
  if st.steps == 0 then throw .fuel
  set { st with steps := st.steps - 1 }
  match v with
  | .int n => return .int n
  | .f64 x => return .f64 x.toBits
  | .f32 x => return .f32 x.toBits
  | .box n => return .box n
  | .iw _ => bug "an hpl Int word reached an observed value (it must be boxed first)"
  | .struct fs => return .struct (← fs.toList.mapM (observe fuel))
  | .sum t fs => return .sum t (← fs.toList.mapM (observe fuel))
  | .ref a => match (← cell a).obj with
    | .ctor t os d => return .ctor t (← os.toList.mapM (observe fuel)) d.toList
    | .nat n => return .nat n
    | .bigint n => return .bint n
    | .str s => return .str s
    | .arr xs => return .arr (← xs.toList.mapM (observe fuel))
    | .sarr e xs => return .sarr e.show (← xs.toList.mapM (observe fuel))
    | .clo f n xs => return .clo f.toString n (← xs.toList.mapM (observe fuel))
    | .mref x => return .mref (← observe fuel x)

def materialize (fuel : Nat) (o : OV) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match o with
  | .int n => return .int n
  | .f64 b => return .f64 (Float.ofBits b)
  | .f32 b => return .f32 (Float32.ofBits b)
  | .box n => return .box n
  | .struct fs => return .struct (← fs.toArray.mapM (materialize fuel))
  | .sum t fs => return .sum t (← fs.toArray.mapM (materialize fuel))
  | .ctor t os d => alloc (.ctor t (← os.toArray.mapM (materialize fuel)) (ByteArray.mk d.toArray))
  | .nat n => alloc (.nat n)
  | .bint n => alloc (.bigint n)
  | .str s => alloc (.str s)
  | .arr xs => alloc (.arr (← xs.toArray.mapM (materialize fuel)))
  | .sarr e xs => alloc (.sarr (match e with | "UInt8" => .u8 | "Float" => .f64 | _ => .obj) (← xs.toArray.mapM (materialize fuel)))
  | .clo f n xs => alloc (.clo f.toName n (← xs.toArray.mapM (materialize fuel)))
  | .mref v => alloc (.mref (← materialize fuel v))

def copyOut (fuel : Nat) (h0 : Nat) (v : Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match v with
  | .struct fs => return .struct (← fs.mapM (copyOut fuel h0))
  | .sum t fs => return .sum t (← fs.mapM (copyOut fuel h0))
  | .ref a =>
    let c ← cell a
    if c.persistent then return v
    if a < h0 then incRef a 1; return v
    match c.obj with
    | .ctor t os d => alloc (.ctor t (← os.mapM (copyOut fuel h0)) d)
    | .arr xs => alloc (.arr (← xs.mapM (copyOut fuel h0)))
    | .sarr e xs => alloc (.sarr e (← xs.mapM (copyOut fuel h0)))
    | .clo f n xs => alloc (.clo f n (← xs.mapM (copyOut fuel h0)))
    | .mref _ => incRef a 1; return v
    | o => alloc o
  | v => return v

def Val.key : Val → List Nat
  | .int n => [0, n.toNat]
  | .f64 x => [1, x.toBits.toNat]
  | .f32 x => [2, x.toBits.toNat]
  | .iw v => [3, v.natAbs, if v < 0 then 1 else 0]
  | .box n => [4, n]
  | .ref a => [5, a]
  | .struct fs => 6 :: fs.size :: fs.toList.flatMap Val.key
  | .sum t fs => 7 :: t :: fs.size :: fs.toList.flatMap Val.key

def unrefRegion (h0 h1 : Nat) (heap : Array Cell) : Array Cell :=
  (List.range (h1 - h0)).foldl (fun h i =>
    match h[h0 + i]? with
    | some c => match c.obj, c.persistent with
      | .mref _, false => h.set! (h0 + i) { c with rc := 0 }
      | _, _ => h
    | none => h) heap

def ownMrefs (h0 : Nat) : List (Nat × Val) → M (List Val)
  | [] => return []
  | (a, v) :: rest => do
    match ((← get).heap[a]?.map (·.obj) : Option Obj) with
    | some (.mref w) =>
      if w.key = v.key then ownMrefs h0 rest else
      setObj a (.mref (← copyOut (2 ^ 63) h0 w))
      return v :: (← ownMrefs h0 rest)
    | _ => ownMrefs h0 rest

def keptRefs (h0 h1 : Nat) : Nat → List Nat → M (List Nat)
  | 0, done => return done
  | k + 1, done => do
    let heap := (← get).heap
    let todo := (List.range (h1 - h0)).filterMap fun i => match heap[h0 + i]? with
      | some c => match c.obj with
        | .mref v => if c.rc > 0 && !c.persistent && !c.freed && !done.contains (h0 + i) then some (h0 + i, v) else none
        | _ => none
      | none => none
    if todo.isEmpty then return done
    todo.forM fun (a, v) => do setObj a (.mref (← copyOut (2 ^ 63) h0 v))
    keptRefs h0 h1 k (todo.map (·.1) ++ done)

def settle (h0 h1 : Nat) (s0 : List (Nat × Val)) : M (List Nat) := do
  let drops ← ownMrefs h0 s0
  let kept ← keptRefs h0 h1 (h1 - h0 + 1) []
  drops.forM decVal
  return kept

def persist (fuel : Nat) (v : Val) : M Unit := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  for a in v.refs do
    let c ← cell a
    unless c.persistent do
      modify fun st => { st with heap := st.heap.set! a { c with persistent := true } }
      for ch in c.obj.children do persist fuel ch

def mkStatic : SVal → M Val
  | .scalar n => return .box n
  | .str s => alloc (.str s) true
  | .clo fn _ arity fs => do alloc (.clo fn arity (← fs.mapM mkStatic).toArray) true
  | .ctor cidx fs => do alloc (.ctor cidx (← fs.mapM mkStatic).toArray ByteArray.empty) true

abbrev Prim := (apply : Val → List Val → M Val) → List Val → M Val

abbrev RawPrim := (counted : Bool) → (call : Lean.Name → List Val → M Val) → List Val → M Val

def lbHole : Val := .struct #[]

def Val.isHole : Val → Bool
  | .struct fs => fs.size == 0
  | _ => false

def lbWalk (counted : Bool) (c : Val) : Nat → Nat → M Unit
  | 0, _ => bug "lb_snoc: the list under construction has no end"
  | k + 1, a => do
    let .ctor 1 os d ← getObj (.ref a) | bug "lb_snoc: the builder holds something that is not a list"
    let (2, some h, some t) := (os.size, os[0]?, os[1]?) | bug "lb_snoc: the builder holds something that is not a list"
    if counted then unless ← exclusive a do bug "lb_snoc: a cell of the list under construction is shared"
    match t with
    | .ref a' => lbWalk counted c k a'
    | _ =>
      unless t.isHole do bug "lb_snoc: the list's last tail is not a hole (not a builder's cell)"
      setObj a (.ctor 1 #[h, c] d)

def lbHoleOf (b : Val) : Option (Val × Nat × Nat) :=
  match b with
  | .struct fs => match fs.size, fs[0]?, fs[1]?, fs[2]? with
    | 3, some h, some (Val.ref a), some (Val.int i) => some (h, a, i.toNat)
    | _, _, _, _ => none
  | _ => none

def lbPrim : LbOp → Bool → List Val → M Val
  | .new => fun _ _ => return .box 0
  | .done => fun counted args => do
      let [b] := args | bug "lb_done: arity"
      let .ref a0 := b | (if b matches .box 0 then return b else bug "lb_done: not a builder")
      lbWalk counted (.box 0) (← get).heap.size a0
      return b
  | .snoc => fun counted args => do
      let [b, e] := args | bug "lb_snoc: arity"
      let c ← alloc (.ctor 1 #[e, lbHole] .empty)
      let .ref a0 := b | (if b matches .box 0 then return c else bug "lb_snoc: not a builder")
      lbWalk counted c (← get).heap.size a0
      return b
  | .hole => fun _ _ => return lbHole
  | .link => fun counted args => do
      let [b, .ref a, .int i] := args | bug "lb_link: arguments"
      if counted then unless ← exclusive a do bug "lb_link: the cell is shared"
      if b matches .box 0 then
        if counted then incRef a 1
        return .struct #[.ref a, .ref a, .int i]
      let some (h, ha, hi) := lbHoleOf b | bug "lb_link: not a builder"
      let .ctor t os d ← getObj (.ref ha) | bug "lb_link: the hole is not in a constructor"
      unless os[hi]?.any Val.isHole do bug "lb_link: the builder's field is not a hole"
      setObj ha (.ctor t (os.set! hi (.ref a)) d)
      if counted then incRef a 1; decVal (.ref ha)
      return .struct #[h, .ref a, .int i]
  | .fin => fun counted args => do
      let [b, v] := args | bug "lb_fin: arity"
      if b matches .box 0 then return v
      let some (h, ha, hi) := lbHoleOf b | bug "lb_fin: not a builder"
      let .ctor t os d ← getObj (.ref ha) | bug "lb_fin: the hole is not in a constructor"
      unless os[hi]?.any Val.isHole do bug "lb_fin: the builder's field is not a hole"
      setObj ha (.ctor t (os.set! hi v) d)
      if counted then decVal (.ref ha)
      return h

def lbOp (fuel : Nat) (counted : Bool) (o : LbOp) (args : List Val) : M Val :=
  match fuel with
  | 0 => throw .fuel
  | _ + 1 => lbPrim o counted args

def lateHole (n : Nat) : Obj := .nat n

def isLateHole (a : Nat) : M Bool := do
  match (← cell a).obj with
  | .nat n => return n < 2 ^ 63
  | _ => return false

def lateFind (h : Nat) (roots : List Nat) : M (List (Nat × Nat)) := do
  let heap := (← get).heap
  let fuel := heap.foldl (fun n c => n + c.obj.children.length) (roots.length + 1)
  let mut seen : Std.HashSet Nat := {}
  let mut todo := roots
  let mut found : List (Nat × Nat) := []
  for _ in [0:fuel] do
    let a :: rest := todo | break
    todo := rest
    if seen.contains a || a == h then continue
    seen := seen.insert a
    let c ← cell a
    if let .ctor _ os _ := c.obj then
      for (o, i) in os.toList.zipIdx do
        let isH := match o with
          | .ref b => b == h
          | _ => false
        if isH then found := (a, i) :: found
    todo := c.obj.children.flatMap Val.refs ++ todo
  return found

def latePrim : LateOp → Bool → List Val → M Val
  | .hole => fun _ _ => alloc (lateHole 0)
  | .note => fun _ args => do
      let [c, .int i] := args | bug "late_note: arguments"
      let .ref a := c | bug "late_note: not a cell"
      let .ctor _ os _ ← getObj c | bug "late_note: not a constructor"
      if let some (.ref h) := os[i.toNat]? then
        if ← isLateHole h then
          unless i.toNat < 2 ^ 32 && a < 2 ^ 30 do bug "late_note: a field or cell index too large for the hole's record"
          setObj h (lateHole (1 + a * 2 ^ 32 + i.toNat))
      return c
  | .fill => fun counted args => do
      let [m, .ref h, v] := args | bug "late_fill: arguments"
      unless ← isLateHole h do bug "late_fill: not a hole"
      match ← lateFind h m.refs with
      | [] =>
        if counted then
          unless (← cell h).rc == 1 do bug "late_fill: the hole is held outside the walk's result"
          decVal v
      | [(a, i)] =>
        let .nat n := (← cell h).obj | bug "late_fill: not a hole"
        unless n == 1 + a * 2 ^ 32 + i do
          bug "late_fill: the hole is not where a note recorded it"
        let .ctor t os d ← getObj (.ref a) | bug "late_fill: the hole is not in a constructor"
        if counted then
          unless (← cell h).rc == 2 do bug "late_fill: the hole is held outside the walk's result"
          unless ← exclusive a do bug "late_fill: the cell holding the hole is shared"
        setObj a (.ctor t (os.set! i v) d)
        if counted then decVal (.ref h)
      | _ => bug "late_fill: the hole is in more than one place"
      if counted then decVal (.ref h)
      return m

def lateOp (fuel : Nat) (counted : Bool) (o : LateOp) (args : List Val) : M Val :=
  match fuel with
  | 0 => throw .fuel
  | _ + 1 => latePrim o counted args

def dropFree (counted : Bool) (args : List Val) : M Val := do
  let [x, _] := args | bug "drop_free: arity"
  let .ref a := x | bug "drop_free: not a cell"
  unless counted do bug "drop_free in an uncounted run"
  unless ← exclusive a do bug s!"drop_free: the cell #{a} is shared or persistent (its fields would be released twice)"
  let .ctor .. ← getObj x | bug "drop_free: not a constructor cell"
  modify fun st => { st with heap := st.heap.set! a { st.heap[a]! with rc := 0, freed := true } }
  return .int 0

def dropOp (fuel : Nat) (counted : Bool) (o : DropOp) (args : List Val) : M Val :=
  match fuel, o with
  | 0, _ => throw .fuel
  | _ + 1, .excl => do
    let [x] := args | bug "drop_excl: arity"
    match x with
    | .ref a => return .int (if counted && (← exclusive a) then 1 else 0)
    | _ => return .int 0
  | _ + 1, .owned => do
    let [x] := args | bug "drop_owned: arity"
    match x with
    | .ref a => return .int (if counted && !(← cell a).persistent then 1 else 0)
    | _ => return .int 0
  | _ + 1, .get => do
    let [x, .int i] := args | bug "drop_get: arity"
    let .ref a := x | bug "drop_get: not a cell"
    unless counted do bug "drop_get in an uncounted run"
    unless ← exclusive a do bug s!"drop_get: the cell #{a} is shared or persistent (its field's reference would be taken twice)"
    let .ctor _ objs _ ← getObj x | bug "drop_get: not a constructor cell"
    let some f := objs[i.toNat]? | bug s!"drop_get: field {i} of a constructor with {objs.size} object fields"
    return f
  | _ + 1, .free _ => dropFree counted args
  | 1, .moveout _ => throw .fuel
  | _ + 2, .moveout w => refuse s!"no semantics for the move-out of a cell of {w.objs} fields (slots {w.slots})"

structure Casts where
  targs : List Place.LTy := []
  ok : Lean.Name → Var → Place.LTy → Array Cell → Val → Bool
  site : Lean.Name → Var → List Place.LTy

def keyCache (ds : Std.HashMap Lean.Name Decl) : Std.HashMap Lean.Name (Thunk (Std.HashMap Var Ty.Lean)) :=
  ds.fold (fun m n d => m.insert n (Thunk.mk fun _ => d.keyMap)) {}

structure Ctx where
  decls : Std.HashMap Lean.Name Decl
  aux : Std.HashMap Lean.Name Decl := {}
  exts : Std.HashMap Lean.Name ExtFn := {}
  adts : Std.HashMap Ty.Key AdtInfo := {}
  shaped : Std.HashSet Ty.Key := Ty.leanShaped adts
  full : Bool := false
  prims : Std.HashMap Lean.Name Prim := {}
  raw : Std.HashMap Lean.Name RawPrim := {}
  counted : Bool := false
  intWord : Bool := false
  plantInt : Bool := false
  plantSum : Bool := false
  facts : Bool := false
  cacheOnce : Bool := facts
  casts : Option Casts := none
  lazyConsts : Bool := false
  heap0 : Array Cell := #[]
  consts0 : Std.HashMap Lean.Name Val := {}
  whyNot : Std.HashMap Lean.Name String := {}
  keys : Std.HashMap Lean.Name (Thunk (Std.HashMap Var Ty.Lean)) := keyCache decls
  auxKeys : Std.HashMap Lean.Name (Thunk (Std.HashMap Var Ty.Lean)) := keyCache aux

def Ctx.policy (cx : Ctx) : ImagePlan.Policy :=
  if cx.full then .full else .native cx.shaped

def Ctx.withDecls (cx : Ctx) (ds : Std.HashMap Lean.Name Decl) : Ctx := { cx with decls := ds, keys := keyCache ds }

abbrev Env := Std.HashMap Var Val

inductive Out where
  | ret (v : Val)
  | jmp (j : JoinId) (vs : List Val) (env : Env)
  | tail (f : Lean.Name) (vs : List Val)

def look (env : Env) (x : Var) : M Val := do
  let some v := env[x]? | bug s!"unbound variable x_{x}"
  return v

def tick : M Unit := do
  let st ← get
  if st.steps == 0 then throw .fuel
  set { st with steps := st.steps - 1 }

def panicEv (what : String) : M Unit := modify fun st => { st with panics := st.panics.push what }

def tagOf (v : Val) : M Nat := do
  match v with
  | .int n => return n.toNat
  | .box n => return n
  | .sum t _ => return t
  | .ref _ => match ← getObj v with
    | .ctor t .. => return t
    | _ => bug "cases on an object that is not a constructor"
  | _ => bug "cases on a float or a struct"

def smallIdx (v : Val) (n : Nat) : Option Nat :=
  match v with
  | .box i => if i < n then some i else none
  | _ => none

def fixedAop (op : AOp) (args : List Val) (fs : Array Val) : M Val := do
  let n := fs.size
  match op, args with
  | .get!, [dflt, _, i] => match smallIdx i n with
    | some j => return fs[j]!
    | none => panicEv "index out of bounds"; return dflt
  | .get, [_, i] =>
    let some j := smallIdx i n | bug "unchecked get of a by-value array out of bounds"
    return fs[j]!
  | .uget, [_, .int i] =>
    unless i.toNat < n do bug "unchecked uget of a by-value array out of bounds"
    return fs[i.toNat]!
  | .set!, [_, i, x] => match smallIdx i n with
    | some j => return .struct (fs.set! j x)
    | none => panicEv "index out of bounds"; return .struct fs
  | .set, [_, i, x] =>
    let some j := smallIdx i n | bug "unchecked set of a by-value array out of bounds"
    return .struct (fs.set! j x)
  | .uset, [_, .int i, x] =>
    unless i.toNat < n do bug "unchecked uset of a by-value array out of bounds"
    return .struct (fs.set! i.toNat x)
  | .swap, [_, i, j] | .swapIfInBounds, [_, i, j] => match smallIdx i n, smallIdx j n with
    | some x, some y => return .struct (fs.swapIfInBounds x y)
    | _, _ => if op matches .swap then bug "unchecked swap of a by-value array out of bounds" else return .struct fs
  | op, args => bug s!"by-value array operation {repr op} with {args.length} arguments"

def strideWords : Ty → Val → Array Val
  | .struct _ { fields := fs, .. }, .struct vs => (fs.zip vs.toList).attach.foldl (fun ws ⟨q, _⟩ => ws ++ strideWords q.1.2 q.2) #[]
  | _, v => #[v]

def strideElem (el : Ty) (ws : Array Val) (i : Nat) : Val × Nat :=
  match el with
  | .struct _ { fields := fs, .. } =>
    let (vs, j) := fs.foldl (fun (vs, j) f => let (v, j) := strideElem f.2 ws j; (vs.push v, j)) (#[], i)
    (.struct vs, j)
  | _ => (ws.getD i (.box 0), i + 1)

def strideElems (el : Ty) (ws : Array Val) : Array Val :=
  let k := el.leaves.length
  (List.range (ws.size / k)).toArray.map fun i => (strideElem el ws (k * i)).1

def noteStrided (what : String) : M Unit := modify fun st => { st with strided := st.strided.insert what }
def noteSum (what : String) : M Unit := modify fun st => { st with sums := st.sums.insert what }

def elems (v : Val) : M (Array Val) := do
  match ← getObj v with
  | .sarr _ xs | .arr xs => return xs
  | _ => bug "array expected"

def scalarChar (n : Nat) : M Char :=
  if (Char.ofNat n).toNat = n then pure (Char.ofNat n) else refuse "_hpl_str_of_arr: a Char that is no Unicode scalar value"

def fusePrim : FuseOp → List Val → M Val
  | .faFill, args => do
    let [c, v] := args | bug "_hpl_fa_fill: arity"
    let some n := smallIdx c (2 ^ 63) | bug "_hpl_fa_fill: out of memory"
    room (1 + n)
    let v ← match v with | .f64 _ => pure v | _ => unboxScalar .f64 v
    alloc (.sarr .f64 (Array.replicate n v))
  | .strOfArr, args => do
    let [a] := args | bug "_hpl_str_of_arr: arity"
    let cs ← (← elems a).toList.mapM fun | .box n => scalarChar n | .int n => scalarChar n.toNat | _ => bug "_hpl_str_of_arr: Char expected"
    alloc (.str (String.ofList cs))
  | .stackLow, _ => return .int 0

def forWrite (cx : Ctx) (a : Val) (unchecked : Bool) : M Nat := do
  let .ref r := a | bug "array expected"
  let o ← getObj a
  if cx.counted then
    if ← exclusive r then return r
    if unchecked then bug s!"unchecked in-place write to a shared array #{r} (invalid write authority)"
    for ch in o.children do incVal ch
    let .ref r' ← alloc o | bug "alloc"
    decVal a
    return r'
  else
    let .ref r' ← alloc o | bug "alloc"
    return r'

def setElems (r : Nat) (xs : Array Val) : M Unit := do
  match ← getObj (.ref r) with
  | .sarr e _ => setObj r (.sarr e xs)
  | .arr _ => setObj r (.arr xs)
  | _ => bug "array expected"

def catIdx : Val → M (Option Nat)
  | .box n => return some n
  | _ => return none

def catArr (v : Val) : M (Nat × Array Val) := do
  let .ref r := v | bug "cat: pointer array expected"
  match ← getObj v with
  | .arr xs | .sarr _ xs => return (r, xs)
  | _ => bug "cat: pointer array expected"

def catLeaf (arg : Nat → M Val) : CatLeaf → M (List (Val × Option (Nat × Nat)))
  | .slice a lo hi rev => do
    let (r, xs) ← catArr (← arg a)
    let x := (← catIdx (← arg lo)).getD xs.size
    let y := match ← catIdx (← arg hi) with | some e => if e < xs.size then e else xs.size | none => xs.size
    let seg := (List.range (y - x)).map fun i => (xs[x + i]!, some (r, x + i))
    return if rev then seg.reverse else seg
  | .get a i d => do
    let (r, xs) ← catArr (← arg a)
    match ← catIdx (← arg i) with
    | some k => if k < xs.size then return [(xs[k]!, some (r, k))] else return [(← arg d, none)]
    | none => return [(← arg d, none)]
  | .elem x => return [(← arg x, none)]

def catPrim (counted own : Bool) (ls : List CatLeaf) (args : List Val) : M Val := do
  let arg (i : Nat) : M Val := match args[i]? with
    | some v => pure v
    | none => bug s!"cat: argument {i + 1} of {args.length}"
  let all := (← ls.mapM (catLeaf arg)).flatten
  let ys := (all.map (·.1)).toArray
  if counted && own then
    let ov ← arg 0
    let (r, xs) ← catArr ov
    let from_ := all.filterMap (·.2)
    if (← exclusive r) && ys.size == xs.size && from_.length == all.length && from_.all (·.1 == r) &&
        (dedup (from_.map (·.2))).length == from_.length then
      setObj r (.arr ys)
      return ov
  if counted then for y in ys do incVal y
  let res ← alloc (.arr ys)
  if counted && own then decVal (← arg 0)
  return res

def ctorObj (cidx size usize ssize : Nat) (fs : List (Slot × Val)) : M Obj := do
  let mut objs := Array.replicate size (Val.box 0)
  let mut data := ByteArray.mk (Array.replicate (usize * 8 + ssize) 0)
  for (s, yv) in fs do
    match s with
    | .obj i => objs := objs.set! i yv
    | s => match slotOff size s with
      | some (off, ty) => data ← writeScalar data off ty yv
      | none => bug "slot"
  return .ctor cidx objs data

def share (cx : Ctx) (v : Val) : M Val := do
  if cx.counted then incVal v
  return v

def i31 (v : Int) : Bool := -2 ^ 31 ≤ v && v < 2 ^ 31
def i62 (v : Int) : Bool := -2 ^ 62 ≤ v && v < 2 ^ 62

def leanInt : Val → M Int
  | .box n => if n < 2 ^ 31 then return n else if n < 2 ^ 32 then return (n : Int) - 2 ^ 32 else bug s!"Int scalar {n} is not a 32-bit pattern"
  | v@(.ref _) => do match ← getObj v with
    | .bigint n => if i31 n then bug s!"big Int object holding {n}, inside [-2^31, 2^31)" else return n
    | _ => bug "Int expected"
  | .iw _ => bug "an hpl Int word where Lean's Int is expected"
  | _ => bug "Int expected"

def mkLeanInt (n : Int) : M Val := if i31 n then return .box (n % 2 ^ 32).toNat else alloc (.bigint n)

def wordInt : Val → M Int
  | .iw v => if i62 v then return v else bug s!"Int word holding {v}, outside [-2^62, 2^62)"
  | v@(.ref _) => do match ← getObj v with
    | .bigint n => if i31 n then bug s!"big Int object holding {n}, inside [-2^31, 2^31)" else return n
    | _ => bug "Int expected"
  | _ => bug "hpl Int word expected"

def mkWord (fast : Bool) (n : Int) : M Val :=
  if (if fast then i62 n else i31 n) then return .iw n else alloc (.bigint n)

def boxInt (cx : Ctx) (v : Val) : M Val := do
  match v with
  | .iw w => mkLeanInt (← wordInt (.iw w))
  | v => do let _ ← wordInt v; share cx v

def unboxInt (cx : Ctx) (v : Val) : M Val := do
  match v with
  | .box _ => return .iw (← leanInt v)
  | v => do let _ ← leanInt v; share cx v

def intPrim (cx : Ctx) (f : Lean.Name) : Option Prim := ((match Prim.op? f with | some (.int o) => some o | _ => none : Option IntOp)).map fun (o : IntOp) =>
  let word := cx.intWord
  let arg (v : Val) : M Int := if word then wordInt v else leanInt v
  let small : Val → Bool := fun | .iw _ => true | _ => false
  let res (fast : Bool) (n : Int) : M Val := if word then mkWord fast n else mkLeanInt n
  let wrap62 (n : Int) : Int := (n + 2 ^ 62) % 2 ^ 63 - 2 ^ 62
  let one : Prim := fun _ args => do
    let [a] := args | bug s!"{f}: one argument expected"
    match o with
    | .neg => res (small a) (-(← arg a))
    | .decNonneg => return .int (if (← arg a) ≥ 0 then 1 else 0)
    | .ofNat => let n ← natVal a; res (a matches .box _ && n < 2 ^ 62) n
    | .negSucc => let n ← natVal a; res (a matches .box _ && n < 2 ^ 62) (-(n : Int) - 1)
    | .natAbs => mkNat (← arg a).natAbs
    | .ofInt t => return .int (((← arg a) % 2 ^ t.sbits).toNat.toUInt64)
    | .add | .sub | .mul | .tdiv | .tmod | .ediv | .emod | .divExact | .decEq | .decLt | .decLe | .toInt _ => bug s!"{f}: one argument expected"
  let two : Prim := fun _ args => do
    let [a, b] := args | bug s!"{f}: two arguments expected"
    let bin (f : Int → Int → Int) : M Val := do res (small a && small b) (f (← arg a) (← arg b))
    let cmp (f : Int → Int → Bool) : M Val := do return .int (if f (← arg a) (← arg b) then 1 else 0)
    match o with
    | .add =>
      let r := (← arg a) + (← arg b)
      if word && cx.plantInt && small a && small b then return .iw (wrap62 r)
      res (small a && small b) r
    | .sub => bin (· - ·) | .mul => bin (· * ·)
    | .tdiv | .divExact => bin Int.tdiv | .tmod => bin Int.tmod | .ediv => bin Int.ediv | .emod => bin Int.emod
    | .decEq => cmp (· == ·) | .decLt => cmp (· < ·) | .decLe => cmp (· ≤ ·)
    | .neg | .decNonneg | .ofNat | .negSucc | .natAbs | .ofInt _ | .toInt _ => bug s!"{f}: two arguments expected"
  match o with
  | .toInt t => fun _ args => do
    let [.int n] := args | bug s!"{f}: one scalar expected"
    let n := n.toNat
    let w := t.sbits
    res true (if n < 2 ^ (w - 1) then (n : Int) else (n : Int) - 2 ^ w)
  | .neg | .decNonneg | .ofNat | .negSucc | .natAbs | .ofInt _ => one
  | .add | .sub | .mul | .tdiv | .tmod | .ediv | .emod | .divExact | .decEq | .decLt | .decLe => two

mutual
def boxStep (fuel : Nat) (cx : Ctx) (action : ImagePlan.Step) (v : Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let t := action.ty
  let g := action.leg
  if g == .keep then return ← share cx v
  let all := g == .slotBox
  match t with
  | .obj => share cx v
  | t@(.struct _ r) =>
    let .struct vs := v | bug "struct value expected"
    if let some (_, e) := t.fixed? then return ← alloc (.arr (← vs.mapM (boxStep fuel cx (cx.policy.step true e))))
    let ⟨size, usize, ssize⟩ := r.leanHdr
    let mut objs := Array.replicate size (Val.box 0)
    let mut data := ByteArray.mk (Array.replicate (usize * 8 + ssize) 0)
    for (f, fv) in (cx.policy.members all r).zip vs.toList do
      match f.lean with
      | .obj j => objs := objs.set! j (← boxStep fuel cx f.step fv)
      | .usize j => data ← writeScalar data ((j - size) * 8) .usize fv
      | .scalar w off _ => data ← writeScalar data ((w - size) * 8 + off) f.step.ty fv
    if size == 0 && usize == 0 && ssize == 0 then return .box r.cidx
    alloc (.ctor r.cidx objs data)
  | .arr e =>
    let xs ← elems v
    let xs ← if e.strided then do noteStrided "box"; pure (strideElems e xs) else pure xs
    alloc (.arr (← xs.mapM (boxStep fuel cx (cx.policy.step true e))))
  | .adt n => convAdt fuel cx n true v
  | .sum n =>
    let .sum tag vs := v | bug s!"box {n}: sum value expected"
    let some c := cx.adts[n]?.bind (·.ctors.find? (·.cidx == tag)) | bug s!"box {n}: no constructor {tag}"
    unless vs.size == c.fields.length do bug s!"box {n}: constructor {tag} with {vs.size} fields, not {c.fields.length}"
    noteSum "box"
    let wtag := if cx.plantSum then 0 else tag
    if c.fields.isEmpty then return .box wtag
    let lh := c.leanHdr
    let mut objs := Array.replicate lh.objs (Val.box 0)
    let mut data := ByteArray.mk (Array.replicate (lh.usize * 8 + lh.ssize) 0)
    for (f, fv) in (cx.policy.members all c).zip vs.toList do
      match f.lean with
      | .obj j => objs := objs.set! j (← boxStep fuel cx f.step fv)
      | s => match slotOff lh.objs s with
        | some (off, t) => data ← writeScalar data off t fv
        | none => bug "slot"
    alloc (.ctor wtag objs data)
  | .int => boxInt cx v
  | t@(.bool ..) | t@(.u8 ..) | t@(.u16 ..) | t@(.u32 ..) | t@(.u64 ..) | t@(.usize ..) | t@(.f64 ..) | t@(.f32 ..) | t@(.u128 ..) => boxScalar t v
def unboxStep (fuel : Nat) (cx : Ctx) (action : ImagePlan.Step) (v : Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let t := action.ty
  let g := action.leg
  if g == .keep then return ← share cx v
  let all := g == .slotBox
  match t with
  | .obj => share cx v
  | t@(.struct _ r) =>
    if let some (k, e) := t.fixed? then
      let xs ← elems v
      unless xs.size == k do bug s!"unbox {t.show}: an array of {xs.size} elements (Len fact)"
      return .struct (← xs.mapM (unboxStep fuel cx (cx.policy.step true e)))
    let o ← match v with
      | .box _ => pure (Obj.ctor 0 #[] .empty)
      | _ => getObj v
    let .ctor _ objs data := o | bug "unbox struct: not a constructor"
    let size := r.leanHdr.objs
    let mut out := #[]
    for f in cx.policy.members all r do
      match f.lean with
      | .obj j => out := out.push (← unboxStep fuel cx f.step (objs.getD j (.box 0)))
      | .usize j => out := out.push (← readScalar data ((j - size) * 8) .usize)
      | .scalar w off _ => out := out.push (← readScalar data ((w - size) * 8 + off) f.step.ty)
    return .struct out
  | .arr e =>
    let xs ← elems v
    let ys ← xs.mapM (unboxStep fuel cx (cx.policy.step true e))
    if e.strided then noteStrided "unbox"; return ← alloc (.sarr e (ys.foldl (· ++ strideWords e ·) #[]))
    alloc (if e matches .obj | .adt _ | .arr _ then .arr ys else .sarr e ys)
  | .adt n => convAdt fuel cx n false v
  | .sum n =>
    let (tag, objs, data) ← match v with
      | .box t => pure (t, #[], ByteArray.empty)
      | _ => do
        let .ctor t os d ← getObj v | bug s!"unbox {n}: not a constructor"
        pure (t, os, d)
    let some c := cx.adts[n]?.bind (·.ctors.find? (·.cidx == tag)) | bug s!"unbox {n}: no constructor {tag}"
    noteSum "unbox"
    let mut out := #[]
    for f in cx.policy.members all c do
      match f.lean with
      | .obj j =>
        let some x := objs[j]? | bug s!"unbox {n}: constructor {tag} read from a cell with {objs.size} object fields"
        out := out.push (← unboxStep fuel cx f.step x)
      | s => match slotOff c.leanHdr.objs s with
        | some (off, t) => out := out.push (← readScalar data off t)
        | none => bug "slot"
    return .sum tag out
  | .int => unboxInt cx v
  | t@(.bool ..) | t@(.u8 ..) | t@(.u16 ..) | t@(.u32 ..) | t@(.u64 ..) | t@(.usize ..) | t@(.f64 ..) | t@(.f32 ..) | t@(.u128 ..) => unboxScalar t v
def convAdt (fuel : Nat) (cx : Ctx) (n : Ty.Key) (toLean : Bool) (v : Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let .ref _ := v | return v
  let some info := cx.adts[n]? | bug s!"no layout for {n}"
  let .ctor tag objs data ← getObj v | bug s!"{n}: not a constructor"
  let some c := info.ctors.find? (·.cidx == tag) | bug s!"{n}: no constructor {tag}"
  let (ph, fields) := cx.policy.cells c
  let lh := c.leanHdr
  let d : ImagePlan.Dir := if toLean then .box else .unbox
  let (dsz, dus, dss) := if toLean then (lh.objs, lh.usize, lh.ssize) else (ph.objs, ph.usize, ph.ssize)
  let ssz := if toLean then ph.objs else lh.objs
  let mut ro := Array.replicate dsz (Val.box 0)
  let mut rd := ByteArray.mk (Array.replicate (dus * 8 + dss) 0)
  for a in fields do
    let f := a.native
    let (src, dst) := a.slots d
    let split := !f.leaves.isEmpty
    let x ← if toLean && split then gatherV objs data ssz f else match src with
      | .obj i => pure (objs.getD i (.box 0))
      | s => match slotOff ssz s with
        | some (off, t) => readScalar data off t
        | none => bug "slot"
    let y ← match a.lean with
      | .obj _ => if toLean then boxStep fuel cx a.step x else unboxStep fuel cx a.step x
      | .usize _ | .scalar .. => pure x
    if !toLean && split then
      for l in f.leaves do
        let w ← pickV y l.path
        match l.slot with
        | .obj i => ro := ro.set! i w
        | s => match slotOff dsz s with
          | some (off, t) => rd ← writeScalar rd off t w
          | none => bug "slot"
    else
      match dst with
      | .obj i => ro := ro.set! i y
      | s => match slotOff dsz s with
        | some (off, t) => rd ← writeScalar rd off t y
        | none => bug "slot"
  alloc (.ctor tag ro rd)
end

def boxF (fuel : Nat) (cx : Ctx) (slot : Bool) (t : Ty) (v : Val) : M Val :=
  boxStep fuel cx (cx.policy.step slot t) v

def unboxF (fuel : Nat) (cx : Ctx) (slot : Bool) (t : Ty) (v : Val) : M Val :=
  unboxStep fuel cx (cx.policy.step slot t) v

def boxU (fuel : Nat) (cx : Ctx) (t : Ty) (v : Val) : M Val := boxF fuel cx false t v

def unboxU (fuel : Nat) (cx : Ctx) (t : Ty) (v : Val) : M Val := unboxF fuel cx false t v


def factExcl (tab : String) (what : String) (v : Val) : M Unit := do
  if let .ref a := v then
    unless ← exclusive a do bug s!"facts: {tab} {what} is not exclusive (a shared or persistent object)"

def boundMiss (env : Env) (bs : List (Var × Nat)) : String :=
  match bs.find? (fun (x, b) => !(env[x]?).all (inBound · b)) with
  | some (x, b) => s!"x_{x} above its bound {b}"
  | none => "no argument above its bound"

def ncAt (write : Option Decl.Write) (f : Lean.Name) (xs : List Operand) : Option Var := do
  let w ← write
  let i ← pushArg? f
  guard (w.spare && xs[i]?.any (·.var == w.target))
  return w.target

def St.sizeAt (st : St) (a : Nat) : Nat :=
  match st.heap[a]? with
  | some c => (match c.obj with | .arr xs | .sarr _ xs => xs.size | _ => 0)
  | none => 0

def St.capOf (st : St) (v : Val) : Nat :=
  match v with
  | .ref a => st.caps a
  | _ => 0

def capRoom (what : String) (v : Val) : M Unit := do
  let .ref a := v | bug s!"facts: nocap {what} is not an array object"
  let st ← get
  unless st.sizeAt a < st.caps a do bug s!"facts: nocap {what} has no spare capacity (size {st.sizeAt a}, capacity known {st.caps a})"

def keepCap (v : Val) (cap : Nat) : M Unit := do
  if cap == 0 then return
  if let .ref a := v then
    modify fun st => { st with caps := fun b => if b == a then max (st.caps b) cap else st.caps b }

def idxOf (v : Val) (usize : Bool) : M Nat :=
  if usize then match v with | .int n => return n.toNat | _ => bug "usize index expected"
  else match v with | .box n => return n | _ => return 2 ^ 64

def swapArgs (usize : Bool) : List Val → Option (Val × Val × Val)
  | [a, i, j] => if usize then some (a, i, j) else none
  | [_, a, i, j, _, _] => if usize then none else some (a, i, j)
  | _ => none

def swapModel (n : Lean.Name) (usize : Bool) (args : List Val) : M Val := do
  let some (a, i, j) := swapArgs usize args | bug s!"{n}: arity"
  let xs ← elems a
  let (i, j) := (← idxOf i usize, ← idxOf j usize)
  unless i < xs.size && j < xs.size do bug s!"{n}: index out of bounds despite its proofs"
  alloc (.arr (xs.swapIfInBounds i j))

def exclSet (n : Lean.Name) (u counted : Bool) (a idx x : Val) (moved : Option Val := none) : M Val := do
  let .ref r := a | bug "array expected"
  let xs ← elems a
  let i ← idxOf idx u
  let some old := xs[i]? | bug s!"unchecked {n}: index {i} out of bounds (size {xs.size})"
  let o ← getObj a
  if let some z := moved then
    unless (o matches .arr _) && z.key == old.key do bug s!"{n}: moved element does not match slot {i}"
  let r ← if counted then do
      unless ← exclusive r do bug s!"unchecked {n} on a shared array (Hoist proved it exclusive)"
      if moved.isNone && (o matches .arr _) then decVal old
      pure r
    else do
      let .ref r' ← alloc o | bug "alloc"
      pure r'
  setObj r (match o with | .sarr e _ => .sarr e (xs.set! i x) | _ => .arr (xs.set! i x))
  return .ref r

def exclSwap (n : Lean.Name) (usize counted : Bool) (args : List Val) : M Val := do
  let some (a, i, j) := swapArgs usize args | bug s!"unchecked {n}: arity"
  let .ref r := a | bug "array expected"
  let xs ← elems a
  let (i, j) := (← idxOf i usize, ← idxOf j usize)
  unless i < xs.size && j < xs.size do bug s!"unchecked {n}: index out of bounds (size {xs.size})"
  let r ← if counted then do
      unless ← exclusive r do bug s!"unchecked {n} on a shared array (Hoist proved it exclusive)"
      pure r
    else do
      let .ref r' ← alloc (← getObj a) | bug "alloc"
      pure r'
  setObj r (.arr (xs.swapIfInBounds i j))
  return .ref r

private def ensureCell (counted : Bool) (v : Val) : M Val := do
  if v matches .box _ then return v
  let .ref a := v | bug "ensure: object expected"
  if counted && (← exclusive a) then return v
  let obj ← getObj v
  if obj matches .clo .. | .mref .. then refuse "ensure: cannot copy a closure or reference"
  let out ← alloc obj
  if counted then
    for child in obj.children do incVal child
    decVal v
  keepCap out ((← get).capOf v)
  return out

private def ensureSpine (fuel : Nat) (counted : Bool) (spine : List (Nat × List Nat))
    (path : Std.HashSet Nat) (v : Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
    tick
    let out ← ensureCell counted v
    let .ref a := v | return out
    if path.contains a then refuse "ensure: cyclic spine"
    let .ref b := out | bug "ensure: lost constructor"
    let .ctor tag fields data ← getObj out | refuse "ensure: expected a constructor in the spine"
    let some slots := spine.lookup tag | return out
    let path := path.insert a
    let mut fields := fields
    for i in slots do
      let some child := fields[i]? | bug s!"ensure: field {i} of a constructor with {fields.size} object fields"
      fields := fields.set! i (← ensureSpine fuel counted spine path child)
    setObj b (.ctor tag fields data)
    return out

def exclOp (counted : Bool) (o : ExclOp) (args : List Val) : M Val := do
  match o with
  | .test =>
    let [x] := args | bug "is_exclusive: arity"
    let .ref a := x | return .int 0
    return .int (if !counted || (← exclusive a) then 1 else 0)
  | .ensure array =>
    let [a] := args | bug s!"{o.name}: arity"
    if array then discard <| elems a
    ensureCell counted a
  | .take op checked =>
    let [z, _, a, i, x, _] := args | bug s!"{o.name}: arity"
    unless op matches .set | .uset do bug s!"{o.name}: invalid slot write"
    let a ← if checked && counted then ensureCell counted a else pure a
    exclSet o.name (op == .uset) counted a i x (some z)
  | .uswap => swapModel o.name true args
  | .write w@(.arr c op) =>
    let roles := ((Prim.rows.find? (·.op == .arr c op)).map (·.roles)).getD []
    match op, roles.idxOf? .arr, roles.idxOf? .idx, roles.idxOf? .val with
    | .swap, _, _, _ => exclSwap w.name false counted args
    | .set, some ai, some ii, some vi | .uset, some ai, some ii, some vi => exclSet w.name (op == .uset) counted args[ai]! args[ii]! args[vi]!
    | _, _, _, _ => bug s!"{o.name}: no model"
  | .write .uswap => exclSwap ExclW.uswap.name true counted args
  | .spare _ =>
    let [a, n] := args | bug "spare: arity"
    match a, n with
    | .ref r, .int k =>
      keepCap a ((← get).sizeAt r + k.toNat)
      return .int 1
    | _, _ => return .int 1

def ncPush (facts : Bool) (av : Option Val) (x : Option Var) (act : M Val) : M Val :=
  match av with
  | none => act
  | some av => do
    if facts then
      if let some x := x then
        factExcl "nocap" s!"x_{x}" av
        capRoom s!"x_{x}" av
    let cap := (← get).capOf av
    let r ← act
    keepCap r cap
    return r

def factShape (x : Var) (n : Nat) (v : Val) : M Unit := do
  let ok ← match v with
    | .ref _ => match ← getObj v with
      | .ctor _ objs _ => pure (objs.size == n)
      | .str _ => pure (n == 0)
      | _ => pure false
    | .box _ => pure false
    | _ => pure true
  unless ok do bug s!"facts: shapes x_{x} is not a cell with {n} object fields"

def factObject (x : Var) (t : Place.TL) (v : Val) : M Unit := do
  if let some n := t.facts.object.bind (·.objs) then factShape x n v

def factShapes (d : Decl) (x : Var) (v : Val) (tag : Nat) : M Unit := do
  for (y, f) in d.shapes do
    if y != x then continue
    match f with
    | .oneCell s sc n =>
      let ok := match v with
        | .ref _ => tag == s
        | .box b => n != 1 || b == sc
        | _ => true
      unless ok do bug s!"facts: shapes x_{x} is not the one cell (tag {s}) or the scalar {sc}"
    | .ctor c s _ _ => if tag == c && s != 0 then factShape x s v
    | .noScalar => pure ()

def checkAssumed (cx : Ctx) (f : Lean.Name) (args : List Val) : M Unit := do
  unless cx.facts do return
  let some d := cx.decls[f]? | return
  for (p, a) in d.formals.zip args do
    unless p.assumed do continue
    let (x, t) := p.binder
    let tab := s!"assumed x_{x} of {f}"
    match p.acomps, t.lay, a with
    | some cs, .struct .., .struct vs => for (c, i) in cs.zipIdx do if c then factExcl "acomps" s!"x_{x} of {f} field {i}" (vs.getD i (.box 0))
    | some cs, _, _ =>
      factExcl "assumed" tab a
      if let .ref _ := a then
        if let .ctor _ objs _ ← getObj a then
          for (c, i) in cs.zipIdx do if c then factExcl "acomps" s!"x_{x} of {f} component {i}" (objs.getD i (.box 0))
    | none, .struct .., _ | none, .sum _, _ => pure ()
    | none, .bool .., _ | none, .u8 .., _ | none, .u16 .., _ | none, .u32 .., _ | none, .u64 .., _ | none, .usize .., _ | none, .f64 .., _ | none, .f32 .., _ | none, .obj .., _ | none, .int .., _ | none, .arr .., _ | none, .adt .., _ | none, .u128 .., _ => factExcl "assumed" tab a

def castOk (cx : Ctx) (d : Decl) (x : Var) (t : Place.LTy) (v : Val) (what : String) : M Unit := do
  let some c := cx.casts | return
  unless c.ok d.name x (t.inst c.targs) (← get).heap v do bug s!"cast: {what} x_{x} in {d.name} does not hold of its value"

def castOps (cx : Ctx) (d : Decl) (env : Env) (as : List Operand) : M Unit := do
  if cx.casts.isNone then return
  for a in as do
    if let some t := a.cast then castOk cx d a.var t (← look env a.var) "the flag on"

def Ctx.marked (cx : Ctx) (ct : Bool) (t : Place.LTy) : Bool :=
  ct || cx.casts.any fun c => (t.inst c.targs).hasNever

def castLet (cx : Ctx) (d : Decl) (x : Var) (ct : Bool) (t : Place.LTy) (v : Val) : M Unit :=
  if cx.marked ct t then castOk cx d x t v "the mark of" else pure ()

def Ctx.enter (cx : Ctx) (d : Decl) (x : Var) : Ctx :=
  { cx with casts := cx.casts.map fun c => { c with targs := (c.site d.name x).map (·.inst c.targs) } }

def Ctx.tailOk (cx : Ctx) (d : Decl) (x : Var) (ct : Bool) (y : Operand) : Bool :=
  match cx.casts with
  | none => true
  | some c => !ct && y.cast.isNone && (c.site d.name x).isEmpty

def headOps : Code → List Operand
  | .let _ _ _ e _ => e.ops
  | .jmp _ xs => xs
  | .cases x _ _ | .ret x => [x]
  | .jp .. | .unreachable | .inc .. | .dec .. => []

private def missingConst (cx : Ctx) (n : Lean.Name) : M α :=
  let why := (cx.whyNot[n]?.map (": " ++ ·)).getD ""
  refuse s!"no value for the constant `{n}`{why}"

private def finishCall (pending : List (Lean.Name × Nat)) (r : Val) : M Val := do
  for (key, fuel) in pending do
    persist fuel r
    modify fun st => { st with consts := st.consts.insert key r }
  return r

mutual
def exec (fuel : Nat) (cx : Ctx) (d : Decl) (env : Env) (c : Code) : M Out := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  tick
  castOps cx d env (headOps c)
  match c with
  | .let x t ct (.call f xs) (.ret y) =>
    if x == y && cx.tailOk d x (cx.marked ct t.ty) y then return .tail f (← xs.mapM (look env ·.var))
    let as ← xs.mapM (look env ·.var)
    checkAssumed cx f as
    let v ← callLoop fuel (cx.enter d x) f as []
    if cx.facts then factObject x t v
    castLet cx d x ct t.ty v
    let env := env.insert x v
    castOps cx d env [y]
    return .ret (← look env y)
  | .let x t ct e k =>
    if cx.facts then
      if let .reset _ y _ := e then
        if d.resets.contains x then factExcl "resets" s!"x_{x} (reset of x_{y})" (← look env y)
      if let .conv cv _ := e then
        if let some o := cv.reuse? then
          if d.resets.contains x then factExcl "resets" s!"x_{x} (box reuse of x_{o.var})" (← look env o.var)
    let v ← tryCatch (exprAt fuel (cx.enter d x) d env (some x) t e) fun
      | .bug m => throw (.bug (if m.endsWith "]" then m else s!"{m} [x_{x} in {d.name}]"))
      | err => throw err
    if cx.facts then factObject x t v
    castLet cx d x ct t.ty v
    exec fuel cx d (env.insert x v) k
  | .jp j ps _ body k =>
    let o ← exec fuel cx d env k
    jpLoop fuel cx d j ps body o
  | .jmp j xs => return .jmp j (← xs.mapM (look env ·.var)) env
  | .cases x alts dflt =>
    let xv ← look env x
    if xv matches .sum .. then noteSum "cases"
    let tag ← tagOf xv
    if cx.facts then factShapes d x xv tag
    match alts.find? (·.1 == tag) with
    | some (_, a) => exec fuel cx d env a
    | none => match dflt with
      | some a => exec fuel cx d env a
      | none => bug s!"cases on x_{x}: no alternative for tag {tag}"
  | .ret x => return .ret (← look env x)
  | .unreachable => bug s!"reached `unreachable` in {d.name}"
  | .inc x n k =>
    unless cx.counted do refuse "inc in an uncounted run"
    let v ← look env x
    if v matches .sum .. then noteSum "inc"
    incVal v n
    exec fuel cx d env k
  | .dec x k =>
    unless cx.counted do refuse "dec in an uncounted run"
    let v ← look env x
    if v matches .sum .. then noteSum "dec"
    if cx.facts then
      if d.releases.isExclusive x then factExcl "frees" s!"x_{x}" v
    decVal v
    exec fuel cx d env k

def jpLoop (fuel : Nat) (cx : Ctx) (d : Decl) (j : JoinId) (ps : List (Var × Place.TL)) (body : Code) (o : Out) : M Out := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match o with
  | .jmp j' vs env =>
    if j' != j then return o
    unless vs.length == ps.length do bug s!"jump to join point {j} with {vs.length} arguments"
    if cx.facts then
      for ((x, t), v) in ps.zip vs do factObject x t v
    let env' := (ps.zip vs).foldl (fun e ((p, _), v) => e.insert p v) env
    let o' ← exec fuel cx d env' body
    jpLoop fuel cx d j ps body o'
  | o => return o

private def callLoop (fuel : Nat) (cx : Ctx) (f : Lean.Name) (args : List Val) (pending : List (Lean.Name × Nat)) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match cx.decls[f]? with
  | some d =>
    unless d.formals.length == args.length do bug s!"call of {f} with {args.length} arguments, it takes {d.formals.length}"
    let bindings := d.formals.zip args
    if cx.facts then
      for (p, v) in bindings do factObject p.x p.tl v
    let env : Env := bindings.foldl (fun e (p, v) => e.insert p.x v) {}
    unless d.formals.all (fun p => p.bound.all fun b => (env[p.x]?).all (inBound · b)) do bug s!"call of {f}: {boundMiss env d.bounds}"
    let mut pending := pending
    if cx.cacheOnce && d.once then
      unless d.formals.isEmpty do bug s!"facts: once {f} has parameters"
      let key := Lean.Name.str f "_hpl_once"
      if let some v := (← get).consts[key]? then return ← finishCall pending v
      pending := (key, fuel) :: pending
    match ← exec fuel cx d env d.body with
    | .ret v => finishCall pending v
    | .tail g ys => checkAssumed cx g ys; callLoop fuel cx g ys pending
    | .jmp j _ _ => bug s!"jump to join point {j} out of {f}"
  | none => match cx.exts[f]? with
    | some e => finishCall pending (← callExt fuel cx e args)
    | none => refuse s!"call of `{f}`: not in the program and no ExtFn"

def borrowedTwins : List Lean.Name := [`Array.ugetBorrowed, `Array.getInternalBorrowed, `Array.get!InternalBorrowed]

def callExt (fuel : Nat) (cx : Ctx) (e : ExtFn) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match e.kind with
  | .const .. => constVal fuel cx e.name
  | .static _ elem vals =>
    let [dflt, i] := args | bug s!"{e.name}: static array read takes 2 arguments"
    match smallIdx i vals.size with
    | some k => return match elem with
      | .f64 => .f64 (Float.ofBits vals[k]!.toUInt64)
      | .f32 => .f32 (Float32.ofBits vals[k]!.toUInt32)
      | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => .int (mask elem vals[k]!.toUInt64)
    | none => panicEv s!"index out of bounds ({e.name})"; return dflt
  | .standard .. | .inline .. | .lean .. | .hpl .. | .cffi .. =>
    if let some (owned, spine) := spineCopy? e.name <|> (if copyPrim e.name then some (false, []) else none) then
      unless args.length == e.params.length do bug s!"{e.name}: arity"
      let [v] := ExtParam.actualArgs args e.params | bug s!"{e.name}: expected one non-erased argument"
      if cx.counted && !owned then incVal v
      if spine.isEmpty then return ← ensureCell cx.counted v
      return ← ensureSpine fuel cx.counted spine {} v
    if let some d := cx.decls[e.name]? then
      if !d.internal then return ← callLoop fuel cx e.name args []
    if let some p := cx.raw[e.name]? then
      return ← p cx.counted (fun f xs => do
        checkAssumed cx f xs
        callLoop fuel cx f xs []) args
    let intP? := if e.int then (match e.kind with | .standard _ => intPrim cx e.name | _ => none) else none
    let prim? := intP? <|> cx.prims[e.name]? <|> (match e.kind with | .standard c => cx.prims[Lean.Name.mkSimple c]? | _ => none)
    let body : M Val := match prim? with
      | some p => p (fun f xs => apply fuel { cx with counted := false } f xs) args
      | none =>
        if cx.aux.contains e.name then callLoop fuel { cx with decls := cx.aux, keys := cx.auxKeys, counted := false, intWord := false, casts := none } e.name args []
        else refuse s!"no semantics for `{e.name}` (C {match e.kind with | .standard c | .inline c | .lean c | .hpl c .. => c | .const .. | .static .. | .cffi .. => ""}){(cx.whyNot[e.name]?.map (": not imported: " ++ ·)).getD ""}"
    let r ← external fuel cx (e.params.map (·.borrow) ++ List.replicate (args.length - e.params.length) false) args body
    if cx.counted && borrowedTwins.contains e.name then decVal r
    return r

def external (fuel : Nat) (cx : Ctx) (borrow : List Bool) (args : List Val) (body : M Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  if !cx.counted then return ← body
  modify fun st => { st with refWrites := (st.heap.size, {}) :: st.refWrites }
  let r ← body
  let (h0, old) :: outer := (← get).refWrites | bug "external: missing reference writes"
  let h1 := (← get).heap.size
  modify fun st => { st with refWrites := outer, heap := unrefRegion h0 h1 st.heap }
  let r ← copyOut fuel h0 r
  let kept ← settle h0 h1 old.toList
  modify fun st => { st with heap := (List.range (h1 - h0)).foldl (fun h i =>
    let a := h0 + i
    if kept.contains a || h[a]!.persistent then h else h.set! a { h[a]! with freed := true }) st.heap }
  for (a, b) in args.zip borrow do
    unless b do decVal a
  return r

def constVal (fuel : Nat) (cx : Ctx) (n : Lean.Name) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  if let some v := (← get).consts[n]? then return v
  unless cx.lazyConsts do missingConst cx n
  let v ← match cx.prims[n]? with
    | some p => p (fun f xs => apply fuel { cx with counted := false } f xs) []
    | none => match cx.aux[n]? with
      | some d => do
        match ← exec fuel { cx with decls := cx.aux, keys := cx.auxKeys, counted := false, intWord := false, casts := none } d {} d.body with
        | .ret v => pure v
        | .tail g ys => callLoop fuel { cx with decls := cx.aux, keys := cx.auxKeys, counted := false, intWord := false, casts := none } g ys []
        | .jmp .. => bug s!"constant {n}: jump out of its body"
      | none => missingConst cx n
  persist fuel v
  modify fun st => { st with consts := st.consts.insert n v }
  return v

def freeFrom (h0 : Nat) (heap : Array Cell) : Array Cell :=
  (List.range (heap.size - h0)).foldl (fun h i =>
    if h[h0 + i]!.persistent then h else h.set! (h0 + i) { h[h0 + i]! with freed := true }) heap

def apply (fuel : Nat) (cx : Ctx) (f : Val) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let .ref a := f | bug "application of a value that is not a closure"
  let .clo fn arity fixed ← getObj f | bug "application of a value that is not a closure"
  if cx.counted then
    if ← exclusive a then modify fun st => { st with heap := st.heap.set! a { st.heap[a]! with freed := true } }
    else
      for x in fixed do incVal x
      decVal f
  let all := fixed.toList ++ args
  if all.length < arity then return ← alloc (.clo fn arity all.toArray)
  let r ← callBoxed fuel cx fn (all.take arity)
  if all.length == arity then return r
  apply fuel cx r (all.drop arity)

def callBoxed (fuel : Nat) (cx : Ctx) (fn : Lean.Name) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let sig : Option (List (Ty × Bool) × Ty) := match cx.decls[fn]? <|> cx.aux[fn]? with
    | some d => some (d.formals.map fun p => (p.tl, p.borrowed), d.ret)
    | none => cx.exts[fn]?.map fun e => (e.params.map fun p => (p.ty, p.borrow), e.ret)
  let some (ps, ret) := sig
    | match cx.prims[fn]? with
      | some p => external fuel cx (args.map fun _ => false) args (p (fun f xs => apply fuel { cx with counted := false } f xs) args)
      | none => refuse s!"closure of `{fn}`: no signature"
  if ps.length < args.length then refuse s!"closure of `{fn}`: {args.length} arguments for {ps.length} parameters (a `void` parameter)"
  unless ps.length == args.length do bug s!"closure of {fn}: {args.length} arguments for {ps.length} parameters"
  let mut xs := #[]
  for ((t, _), a) in ps.zip args do
    if t.isScalar then
      xs := xs.push (← unboxScalar t a)
      if cx.counted then decVal a
    else xs := xs.push a
  let r ← callLoop fuel cx fn xs.toList []
  if cx.counted then
    for ((t, b), a) in ps.zip args do
      if b && !t.isScalar then decVal a
  if ret.isScalar then boxScalar ret r else return r

def keysOf (cx : Ctx) (d : Decl) : Std.HashMap Var Ty.Lean :=
  match cx.keys[d.name]? with
  | some m => m.get
  | none => d.keyMap

def exprAt (fuel : Nat) (cx : Ctx) (d : Decl) (env : Env) (dst : Option Var) (t : Place.TL) (e : Expr) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let v (x : Var) := look env x
  match e with
  | .lit l => match l with
    | .bool b => return .int (if b then 1 else 0)
    | .int ty n => return .int (mask ty n.toUInt64)
    | .f64 b => return .f64 (Float.ofBits b)
    | .f32 b => return .f32 (Float32.ofBits b)
    | .nat n => mkNat n
    | .erased => return .box 0
    | .str s => alloc (.str s)
    | .static s => mkStatic s
    | .boxed ty bits => boxScalar ty (ofBits ty bits) true
  | .var x => v x
  | .call f xs =>
    let as ← xs.mapM (v ·.var)
    checkAssumed cx f as
    callLoop fuel cx f as []
  | .prim f xs =>
    let some ext := cx.exts[f]? | bug s!"no ExtFn for `{f}`"
    let args ← xs.mapM (v ·.var)
    ncPush cx.facts ((pushArg? f).bind (args[·]?)) (ncAt (dst.bind (d.writes.at? · e)) f xs) (callExt fuel cx ext args)
  | .ctor cidx size usize ssize fs =>
    if size == 0 && usize == 0 && ssize == 0 then return .box cidx
    alloc (← ctorObj cidx size usize ssize (← fs.mapM fun (s, y) => return (s, ← v y)))
  | .reset n x moved =>
    let xv ← v x
    let .ref a := xv | return .box 0
    if !cx.counted then return .box 0
    if ← exclusive a then
      let .ctor t objs data ← getObj xv | bug "reset of an object that is not a constructor"
      unless objs.size == n do bug s!"reset of a constructor with {objs.size} object fields, not {n}"
      for (o, i) in objs.zipIdx do
        unless moved.any (·.1 == i) do decVal o
      setObj a (.ctor t (Array.replicate n (.box 0)) data)
      return xv
    for (_, y) in moved do incVal (← v y)
    decVal xv
    return .box 0
  | .reuse tok cidx size usize ssize _ fs =>
    let o ← ctorObj cidx size usize ssize (← fs.mapM fun (s, y) => return (s, ← v y))
    match ← v tok with
    | .ref a =>
      let .ctor _ objs data ← getObj (.ref a) | bug "reuse of a token that is not a constructor cell"
      unless objs.size == size && data.size == usize * 8 + ssize do bug "reuse of a cell with another layout"
      setObj a o
      return .ref a
    | _ => if size == 0 && usize == 0 && ssize == 0 then return .box cidx else alloc o
  | .proj s x =>
    let xv ← v x
    let .ctor _ objs data ← getObj xv | bug s!"proj of x_{x}: not a constructor object"
    match s with
    | .obj i => match objs[i]? with
      | some f => return f
      | none => bug s!"proj {i} of a constructor with {objs.size} object fields"
    | s => match slotOff objs.size s with
      | some (off, ty) => readScalar data off ty
      | none => bug "slot"
  | .conv c x =>
    match c.kind t.key with
    | .box => match c.held with
      | .struct .. | .arr _ | .adt _ | .int | .sum _ => boxF fuel cx c.slot c.held (← v x)
      | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .u128 .. => boxScalar c.held (← v x)
    | .unbox => match c.held with
      | .struct .. | .arr _ | .adt _ | .int | .sum _ => unboxF fuel cx c.slot c.held (← v x)
      | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .u128 .. => unboxScalar c.held (← v x)
    | .rebox =>
      let some old := c.reuse? | bug "boxReuse: no old operand"
      let ty := c.held
      let ov ← v old
      let xv ← v x
      match ov with
      | .ref a =>
        if cx.counted && (← exclusive a) then
          let .ctor 0 os data ← getObj ov | bug "boxReuse: old is not a box"
          unless os.isEmpty do bug "boxReuse: old is not a box"
          setObj a (.ctor 0 #[] (← writeScalar data 0 ty xv))
          return ov
        if cx.counted then decVal ov
        boxScalar ty xv
      | _ => bug "boxReuse: old is not a heap box"
    | .natSmall =>
      let ty := c.held
      match ← v x with
      | .box n =>
        if 2 ^ 63 ≤ n then bug s!"natSmall of x_{x}: the tagged scalar {n} is not a Lean Nat (at least 2^63)"
        return match ty with
        | .f64 => .f64 n.toUInt64.toFloat
        | .f32 => .f32 n.toUInt64.toFloat32
        | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => .int (mask ty n.toUInt64)
      | _ => bug s!"natSmall of x_{x}, a big Nat (Narrow proved it small)"
    | .retag => v x
    | .reshape =>
      if cx.counted then bug s!"a reshape of x_{x} after reference counting (Hpl.Realize)"
      let o ← match c.src with
        | .struct .. | .arr _ | .adt _ | .int | .sum _ => boxU fuel cx c.src (← v x)
        | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .u128 .. => boxScalar c.src (← v x)
      match c.dst with
      | .struct .. | .arr _ | .adt _ | .int | .sum _ => unboxU fuel cx c.dst o
      | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .u128 .. => unboxScalar c.dst o
    | .natBox =>
      let .int n ← v x | bug "natBox of a non-integer"
      if n.toNat ≥ 2 ^ 63 then bug s!"natBox of {n} ≥ 2^63"
      return .box n.toNat
  | .pap fn _ arity xs =>
    unless xs.length < arity do bug s!"closure of {fn} with {xs.length} of {arity} arguments"
    alloc (.clo fn arity (← xs.toArray.mapM (v ·.var)))
  | .ap f xs => apply fuel cx (← v f) (← xs.mapM (v ·.var))
  | .arith op x y =>
    if let .iw a ← v x then
      let .iw b ← v y | bug "arith on Int words and a non-word"
      let w (n : Int) : M Val := if i62 n then return .iw n else bug s!"IntRange: {n} outside 62 bits"
      let bool (c : Bool) : Val := .int (if c then 1 else 0)
      return ← match op with
        | .add => w (a + b) | .sub => w (a - b) | .mul => w (a * b)
        | .lt => pure (bool (a < b)) | .le => pure (bool (a ≤ b)) | _ => pure (bool (a == b))
    let .int a ← v x | bug "arith on a non-integer"
    let .int b ← v y | bug "arith on a non-integer"
    if op == .subx && a < b then bug s!"subx {a} - {b}: below zero (Hpl.Narrow proved the second at most the first)"
    let bool (c : Bool) : Val := .int (if c then 1 else 0)
    return match op with
      | .add => .int (a + b) | .mul => .int (a * b) | .sub => .int (if a ≥ b then a - b else 0)
      | .subx => .int (a - b)
      | .lt => bool (a < b) | .le => bool (a ≤ b) | .eq => bool (a == b)
      | .div => .int (if b == 0 then 0 else a / b) | .mod => .int (if b == 0 then a else a % b)
      | .shr => .int (if b < 64 then a >>> b else 0)
  | .wide op xs => do
    match wideCore op ((← xs.mapM (v ·.var)).map wArg) with
    | .ok r => return r
    | .error s => bug s
  | .natCmp op x y smallRight =>
    let (xv, yv) := (← v x, ← v y)
    match (if smallRight then yv else xv) with
    | .box _ => pure ()
    | _ => bug s!"natCmp: the operand proved small is a big Nat"
    let (a, b) := (← natVal xv, ← natVal yv)
    unless canonNat xv a && canonNat yv b do bug s!"natCmp: a Nat not in Lean's form (x_{x} = {a}, x_{y} = {b})"
    return .int (if (match op with | .lt => decide (a < b) | .le => decide (a ≤ b) | _ => a == b) then 1 else 0)
  | .mk xs => return .struct (← xs.toArray.mapM (v ·.var))
  | .field i x =>
    let .struct fs ← v x | bug s!"field of x_{x}: not a struct"
    let some f := fs[i]? | bug s!"field {i} of a {fs.size}-field struct"
    return f
  | .vmk c xs =>
    noteSum "vmk"
    return .sum c (← xs.toArray.mapM (v ·.var))
  | .vfield c i x =>
    let .sum t fs ← v x | bug s!"vfield of x_{x}: not a sum"
    unless t == c do bug s!"vfield of constructor {c} of x_{x}, whose tag is {t}"
    let some f := fs[i]? | bug s!"vfield {i} of a constructor with {fs.size} fields"
    noteSum "vfield"
    return f
  | .op (.arr op el) xs =>
    let write := (dst.bind (d.writes.at? · e)).filter fun w => (op.target? xs).any (·.var == w.target)
    if cx.facts && op.owned == .push then
      if let some w := write.filter (·.spare) then factExcl "nocap" s!"x_{w.target}" (← v w.target)
    aop fuel cx d el op (← xs.mapM (v ·.var)) write.isSome
  | .op (.late o) xs => do lateOp fuel cx.counted o (← xs.mapM (v ·.var))
  | .op (.lb o) xs => do lbOp fuel cx.counted o (← xs.mapM (v ·.var))
  | .op (.drop o) xs => do dropOp fuel cx.counted o (← xs.mapM (v ·.var))
  | .op (.cat o) xs => do
    let args ← xs.mapM (v ·.var)
    match fuel with
    | 0 => throw .fuel
    | _ + 1 => catPrim cx.counted o.own o.leaves args
  | .op (.excl o) xs => do
    let args ← xs.mapM (v ·.var)
    match fuel, o with
    | 0, _ => throw .fuel
    | fuel + 1, .uswap => external fuel cx (o.params.map (·.borrow) ++ List.replicate (args.length - o.params.length) false) args (exclOp cx.counted o args)
    | _ + 1, .ensure _ | _ + 1, .test | _ + 1, .write _ | _ + 1, .take .. | _ + 1, .spare _ => exclOp cx.counted o args
  | .op (.clo .keep) _ => return .int 0
  | .op (.clo o@(.call _)) xs => do
    let args ← xs.mapM (v ·.var)
    callExt fuel cx o.ext args
  | .op (.clo (.test t k)) xs => do
    let [c] ← xs.mapM (v ·.var) | bug "clo_is: arity"
    let .clo fn _ fixed ← getObj c | bug "clo_is of a value that is not a closure"
    return .int (if fn == t.tested && fixed.size == k then 1 else 0)
  | .op (.clo (.get i)) xs => do
    let [c] ← xs.mapM (v ·.var) | bug "clo_get: arity"
    let .clo _ _ fixed ← getObj c | bug "clo_get of a value that is not a closure"
    let some a := fixed[i]? | bug s!"clo_get {i} of a closure holding {fixed.size}"
    return a
  | .op (.fuse o) xs => do
    let args ← xs.mapM (v ·.var)
    match fuel, o with
    | 0, _ => throw .fuel
    | fuel + 1, .strOfArr => external fuel cx (true :: List.replicate (args.length - 1) false) args (fusePrim o args)
    | _ + 1, .faFill | _ + 1, .stackLow => fusePrim o args

def aop (fuel : Nat) (cx : Ctx) (_d : Decl) (el : Ty) (op : AOp) (args : List Val) (uniq : Bool) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let bor := op matches .ugetBor | .getBor | .getBor!
  let op := op.owned
  let isAdt := el matches .obj | .adt _ | .arr _
  if el.strided then noteStrided ((reprStr op).splitOn ".").getLast!
  let owns := el.holds
  let k := if el.strided then el.leaves.length else 1
  let flat (x : Val) : Array Val := if el.strided then strideWords el x else #[x]
  let elAt (ws : Array Val) (i : Nat) : Val := if el.strided then (strideElem el ws (k * i)).1 else ws[i]!
  let size (a : Val) : M Nat := return (← elems a).size / k
  let unchecked := uniq && !isAdt && (op matches .set! | .set | .uset | .swap | .swapIfInBounds)
  let readEl (x : Val) : M Val := if owns && !bor then share cx x else pure x
  let write (a : Val) (i : Nat) (x : Val) : M Val := do
    let r ← forWrite cx a unchecked
    let ws ← elems (.ref r)
    if owns && cx.counted then for w in ws.extract (k * i) (k * i + k) do decVal w
    setElems r ((flat x).zipIdx.foldl (fun ws (w, j) => ws.set! (k * i + j) w) ws)
    return .ref r
  if let some fs := (match op.arrayArg.bind (args[·]?) with | some (Val.struct fs) => some fs | _ => none) then return ← fixedAop op args fs
  match op, args with
  | .size, [a] => return .box (← size a)
  | .usize, [a] => return .int (← size a).toUInt64
  | .get!, [dflt, a, i] =>
    match smallIdx i (← size a) with
    | some j => readEl (elAt (← elems a) j)
    | none =>
      panicEv "index out of bounds"
      if el.isScalar || bor then pure dflt else if el.strided then share cx dflt else unboxF fuel cx true el dflt
  | .get, [a, i] =>
    let some j := smallIdx i (← size a) | bug "unchecked get out of bounds"
    readEl (elAt (← elems a) j)
  | .uget, [a, .int i] =>
    unless i.toNat < (← size a) do bug "unchecked uget out of bounds"
    readEl (elAt (← elems a) i.toNat)
  | .set!, [a, i, x] =>
    match smallIdx i (← size a) with
    | some j => write a j x
    | none =>
      panicEv "index out of bounds"
      if owns && cx.counted then decVal x
      return a
  | .set, [a, i, x] =>
    let some j := smallIdx i (← size a) | bug "unchecked set out of bounds"
    write a j x
  | .uset, [a, .int i, x] =>
    unless i.toNat < (← size a) do bug "unchecked uset out of bounds"
    write a i.toNat x
  | .push, [a, x] =>
    let r ← forWrite cx a false
    setElems r ((← elems (.ref r)) ++ flat x)
    return .ref r
  | .pop, [a] =>
    if (← size a) == 0 then return a
    let r ← forWrite cx a false
    let ws ← elems (.ref r)
    if owns && cx.counted then for w in ws.extract (ws.size - k) ws.size do decVal w
    setElems r (ws.extract 0 (ws.size - k))
    return .ref r
  | .swap, [a, i, j] | .swapIfInBounds, [a, i, j] =>
    let n ← size a
    match smallIdx i n, smallIdx j n with
    | some x, some y =>
      let r ← forWrite cx a unchecked
      setElems r ((List.range k).foldl (fun ws w => ws.swapIfInBounds (k * x + w) (k * y + w)) (← elems (.ref r)))
      return .ref r
    | _, _ => if op matches .swap then bug "unchecked swap out of bounds" else return a
  | .replicate, [c, x] =>
    let some n := smallIdx c (2 ^ 63) | bug "replicate: out of memory"
    room (1 + n)
    if owns && cx.counted then
      if n == 0 then decVal x else incVal x (n - 1)
    alloc (if isAdt then .arr (Array.replicate n x) else .sarr el (Array.replicate n (flat x)).flatten)
  | .mkEmpty, [_] => alloc (if isAdt then .arr #[] else .sarr el #[])
  | .append, [a, b] =>
    let ys ← elems b
    if ys.isEmpty then return a
    if owns && cx.counted then for y in ys do incVal y
    let r ← forWrite cx a false
    setElems r ((← elems (.ref r)) ++ ys)
    return .ref r
  | .reverse, [a] =>
    let n ← size a
    let r ← forWrite cx a false
    let ws ← elems (.ref r)
    setElems r ((List.range n).reverse.foldl (fun out i => out ++ ws.extract (k * i) (k * i + k)) #[])
    return .ref r
  | .shrink, [a, n] =>
    let some m := smallIdx n (← size a) | return a
    let r ← forWrite cx a false
    let ws ← elems (.ref r)
    if owns && cx.counted then for w in ws.extract (k * m) ws.size do decVal w
    setElems r (ws.extract 0 (k * m))
    return .ref r
  | .extract, [a, s, e] =>
    let n ← size a
    let i := (smallIdx s n).getD n
    let j := (smallIdx e n).getD n
    let ws := (← elems a).extract (k * i) (k * j)
    if owns && cx.counted then for w in ws do incVal w
    alloc (if isAdt then .arr ws else .sarr el ws)
  | .small m, [a] =>
    let ws ← elems a
    let words := match a with | .ref _ => true | _ => false
    let isS ← (do match ← getObj a with | .sarr .. => pure true | _ => pure false : M Bool)
    if el == .obj then return .int (if words && ws.size ≤ 4096 && ws.all (· matches .box _) then 1 else 0)
    return .int (if el.strided && words && (if isS then ws.zipIdx.all fun (w, i) => !m.testBit (i % k) || w matches .box _ else ws.isEmpty) then 1 else 0)
  | op, args => bug s!"array operation {repr op} with {args.length} arguments"
end

def expr (fuel : Nat) (cx : Ctx) (d : Decl) (env : Env) (t : Place.TL) (e : Expr) : M Val :=
  exprAt fuel cx d env none t e

def callFn (fuel : Nat) (cx : Ctx) (f : Lean.Name) (args : List Val) : M Val :=
  callLoop fuel cx f args []

structure Ends where
  params : List (Option (Ty × Bool)) := []
  ret : Option (Ty × Bool) := none
  keys : List (Option Ty.Lean) := []
  retKey : Option Ty.Lean := none
  canon : Ty.Lean → Option Ty := fun _ => none
  field : Ty.Lean → Nat → Slot → Option (Ty.Lean × Bool) := fun _ _ _ => none

def boxEnd (fuel : Nat) (cx : Ctx) (t : Ty) (slot : Bool) (v : Val) : M Val :=
  if slot && t.keptInSlot then pure v else boxF fuel cx slot t v

def unboxEnd (fuel : Nat) (cx : Ctx) (t : Ty) (slot : Bool) (v : Val) : M Val :=
  if slot && t.keptInSlot then pure v else unboxF fuel cx slot t v

def enterEnd (fuel : Nat) (cx : Ctx) (e : Option (Ty × Bool)) (v : Val) : M Val := do
  let some (t, slot) := e | return v
  let own ← unboxU fuel { cx with full := true } t v
  let w ← boxEnd fuel cx t slot own
  if cx.counted then
    decVal v
    unless slot && t.keptInSlot do decVal own
  return w

def leaveEnd (fuel : Nat) (cx : Ctx) (e : Option (Ty × Bool)) (r : Val) : M Val := do
  let some (t, slot) := e | return r
  let own ← unboxEnd fuel cx t slot r
  let w ← boxU fuel { cx with full := true } t own
  if cx.counted then
    decVal r
    unless slot && t.keptInSlot do decVal own
  return w

def cellEnd (fuel : Nat) (cx : Ctx) (en : Ends) (enter : Bool) (seen : Std.HashSet Nat) (key : Ty.Lean) (slot : Bool) (v : Val) :
    M (Val × Std.HashSet Nat) := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
    match en.canon key with
    | some t@(.adt _) | some t@(.arr _) | some t@(.struct ..) | some t@(.sum _) =>
      let w ← if enter then enterEnd fuel cx (some (t, slot)) v else leaveEnd fuel cx (some (t, slot)) v
      return (w, seen)
    | _ =>
      let .ref a := v | return (v, seen)
      if seen.contains a then return (v, seen)
      let .ctor tag os data ← getObj v | return (v, seen.insert a)
      let mut seen := seen.insert a
      let mut os' := os
      for (o, i) in os.zipIdx do
        let some (fk, p) := en.field key tag (.obj i) | continue
        let (w, s) ← cellEnd fuel cx en enter seen fk p o
        seen := s
        os' := os'.set! i w
      setObj a (.ctor tag os' data)
      return (v, seen)

def enterEnds (fuel : Nat) (cx : Ctx) (en : Ends) (i : Nat) (v : Val) : M Val := do
  match (en.params[i]?).join, (en.keys[i]?).join with
  | some e, _ => enterEnd fuel cx (some e) v
  | none, some k => return (← cellEnd fuel cx en true {} k false v).1
  | none, none => return v

def leaveEnds (fuel : Nat) (cx : Ctx) (en : Ends) (r : Val) : M Val := do
  match en.ret, en.retKey with
  | some e, _ => leaveEnd fuel cx (some e) r
  | none, some k => return (← cellEnd fuel cx en false {} k false r).1
  | none, none => return r

structure Run where
  result : Except Err OV
  panics : Array String := #[]
  out : String := ""
  leaked : Nat := 0
  steps : Nat := 0
  strided : Array String := #[]
  sums : Array String := #[]

def runM (cx : Ctx) (f : Lean.Name) (args : List OV) (fuel : Nat) (ends : Ends := {}) : M (OV × Nat) := do
  let some d := cx.decls[f]? | refuse s!"`{f}` is not in the program"
  let vs ← args.mapM (materialize fuel)
  let vs ← vs.zipIdx.mapM fun (v, i) => enterEnds fuel cx ends i v
  let r ← callFn fuel cx f vs
  if cx.counted then
    for (p, a) in d.formals.zip vs do
      if p.borrowed then decVal a
  let r ← leaveEnds fuel cx ends r
  let o ← observe fuel r
  if cx.counted then
    decVal r
  let live := (← get).heap.foldl (fun n c => if c.freed || c.persistent then n else n + 1) 0
  return (o, if cx.counted then live else 0)

def Ctx.start (cx : Ctx) (steps : Nat) : St := { steps, heap := cx.heap0, consts := cx.consts0 }

def run (cx : Ctx) (f : Lean.Name) (args : List OV) (steps : Nat := 1000000) (fuel : Nat := 100000000) (ends : Ends := {}) : Run :=
  match (runM cx f args fuel ends).run (cx.start steps) with
  | .ok ((o, live), st) => { result := .ok o, panics := st.panics, out := st.out, leaked := live, steps := steps - st.steps,
                             strided := st.strided.toArray.qsort (· < ·), sums := st.sums.toArray.qsort (· < ·) }
  | .error e => { result := .error e }

def applyRun (cx : Ctx) (f : OV) (args : List OV) (steps : Nat := 1000000) (fuel : Nat := 100000000) : Run :=
  let m : M OV := do
    let c ← materialize fuel f
    let vs ← args.mapM (materialize fuel)
    let r ← apply fuel cx c vs
    let o ← observe fuel r
    if cx.counted then decVal r
    return o
  match m.run (cx.start steps) with
  | .ok (o, st) => { result := .ok o, panics := st.panics, out := st.out, steps := steps - st.steps }
  | .error e => { result := .error e }

def constNames (cx : Ctx) : List Lean.Name :=
  (cx.exts.toList.filterMap fun (n, e) =>
    if e.kind matches .const .. && (cx.prims.contains n || cx.aux.contains n) then some n else none).mergeSort
    fun a b => a.quickCmp b != .gt

def initCx (cx : Ctx) : Ctx :=
  { cx with decls := cx.aux, keys := cx.auxKeys, counted := false, intWord := false, facts := false, cacheOnce := false, lazyConsts := true, casts := none }

theorem initCx_casts (cx : Ctx) : (initCx cx).casts = none := by delta initCx; rfl

def initialise (cx : Ctx) (steps : Nat := 1000000) (fuel : Nat := 100000000) : Ctx := Id.run do
  let mut st : St := { heap := cx.heap0, consts := cx.consts0 }
  for n in constNames cx do
    if st.consts.contains n then continue
    if let .ok (_, st') := (constVal fuel (initCx cx) n).run { st with steps } then
      st := { st' with heap := freeFrom st.heap.size st'.heap }
  return { cx with heap0 := st.heap, consts0 := st.consts }

end Hpl.Interp
