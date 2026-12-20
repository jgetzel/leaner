-- decls: f0 f1 f2 f3 hApp hAppF
import Std.Data.HashMap
structure Pt where
  a : UInt64
  b : Float
  c : UInt8
  n : Nat
structure Q where
  a : UInt64
  b : Float
  c : UInt8
  d : Bool
deriving Inhabited
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Q.show (q : Q) : String := s!"Q {q.a} {q.b.toBits} {q.c} {q.d}"
def Shape.show : Shape → String
  | .circle r => s!"circle {r.toBits}" | .rect w h t => s!"rect {w} {h} {t}" | .empty => "empty"
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat
@[noinline] partial def hSumF (a : FloatArray) (i : Nat) (acc : Float) : Float :=
  if i < a.size then hSumF a (i + 1) (acc + a[i]!) else acc
@[noinline] partial def hSumA (a : Array UInt64) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then hSumA a (i + 1) (acc + a[i]! * (i * 3 + 1).toUInt64) else acc
@[noinline] partial def hSumB (a : ByteArray) (i : Nat) (acc : UInt8) : UInt8 :=
  if i + 1 < a.size then hSumB a (i + 1) (acc + a[i]! + a[i + 1]!) else acc
@[noinline] def hAdd3 (a b c : UInt64) : UInt64 := a * 3 + b + c
@[noinline] def hMix (a : UInt8) (n : Nat) (f : Float) : Float := f + a.toFloat + n.toFloat
@[noinline] def hApp (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline] def hAppF (f : Float → Float) (x : Float) : Float := f (f x)
def hIdN {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdN n f
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
@[noinline] partial def hCnt (n i acc : Nat) : Nat :=
  if i < n % 12 then hCnt n (i + 1) (acc + i * n) else acc
set_option linter.unusedVariables false
@[noinline] def f0 (a0 : Q) (a1 : Q) (a2 : UInt64) : (Array (UInt64 × Float)) :=
  let v0 : Nat := (165 : Nat)
  (((((if false then (#[(((7 : UInt64), (Float.ofNat 386)) : UInt64 × Float), (((50457286312564900 : UInt64), (0.0 : Float)) : UInt64 × Float), (((4607182418800017408 : UInt64), (Float.ofNat 460)) : UInt64 × Float)] : Array (UInt64 × Float)) else (#[(((166749734714104 : UInt64), (Float.ofNat 71)) : UInt64 × Float)] : Array (UInt64 × Float)))).push (((a2, (Float.ofBits 31171031858474)) : UInt64 × Float)))).set! ((a2) % 8).toNat (((14240679 : UInt64), (Float.ofNat 890)) : UInt64 × Float))

partial def l1 (i : UInt64) (n : UInt64) (acc : Bool) (a0 : (Array Q)) (a1 : USize) (a2 : UInt64) : Bool :=
  let v0 : USize := ((if (acc || acc) then (a1 + a1) else a1) * ((Float.ofNat 150)).toUSize)
  let v1 : (Array Float) := ((#[(-(if acc then (Float.ofBits 77044373637626) else (Float.ofBits 256))), (0.0 : Float)] : Array Float))
  if i < n then l1 (i + 1) n acc a0 a1 a2 else acc

@[noinline] def f1 (x : UInt64) (acc0 : Bool) (a0 : (Array Q)) (a1 : USize) (a2 : UInt64) : Bool := l1 0 (x % 12) acc0 a0 a1 a2

@[noinline] def f2 (x : UInt64) (r : IO.Ref (UInt64 × Float)) (cell : IO.Ref UInt64) (msg : String) (a0 : (Std.HashMap UInt64 UInt64)) : IO (UInt64 × Float) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (((143 : UInt8) &&& (170 : UInt8))).toUInt64)
    if ((f1 ((hRun (hMkFn i ("" : String)) i)) (f1 i false (#[(⟨(20 : UInt64), (Float.ofBits 55036787488), (255 : UInt8), false⟩ : Q)] : Array Q) (16500040 : USize) (959209804694 : UInt64)) ((Array.replicate ((i) % 8).toNat (⟨(4294967295 : UInt64), (3.0e-2 : Float), (0 : UInt8), false⟩ : Q))) (4294967295 : USize) (((hIdN 1 hApp) (hAdd3 i 2) (0 : UInt64) + hIdN 2 (hAdd3 i) 4 (0 : UInt64))))) && i % 5 == 5 then throw (IO.userError msg)
    let acc ← r.get
    r.set ((((if ((1113390561 : UInt32) <= (43711 : UInt32)) then (((#[(((2869998093291534335 : UInt64), (1.0e10 : Float)) : UInt64 × Float), (((17095155066151806638 : UInt64), (Float.ofNat 312)) : UInt64 × Float), (((9221120237041090560 : UInt64), (Float.ofNat 535)) : UInt64 × Float)] : Array (UInt64 × Float)))[((i) % 8).toNat]!) else (((acc).1 + i, (acc).2)))).1 + i, ((if ((1113390561 : UInt32) <= (43711 : UInt32)) then (((#[(((2869998093291534335 : UInt64), (1.0e10 : Float)) : UInt64 × Float), (((17095155066151806638 : UInt64), (Float.ofNat 312)) : UInt64 × Float), (((9221120237041090560 : UInt64), (Float.ofNat 535)) : UInt64 × Float)] : Array (UInt64 × Float)))[((i) % 8).toNat]!) else (((acc).1 + i, (acc).2)))).2))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f3 (x : UInt64) (r : IO.Ref UInt8) (cell : IO.Ref UInt64) (msg : String) (a0 : String) (a1 : Bool) : IO UInt8 := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (((4845873199050653696 : UInt64)).toUInt16).toUInt64)
    if (((if a1 then (294971441 : UInt32) else (65535 : UInt32)) <= (255 : UInt32))) && i % 5 == 4 then throw (IO.userError msg)
    r.modify fun acc => ((((hAppF (hMix (0 : UInt8) (1180591620717411303424 + 167 : Nat)) (Float.ofNat 457)))).toUInt8 / (acc * acc))
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

def run (z : UInt64) : IO Unit := do
  IO.println s!"f0: {((f0 (⟨((995795923790 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((57 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) (⟨((9223372036854775808 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((23 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((9221120237041090560 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((64509 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 860)).toBits ^^^ z)), ((215 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) (⟨((138212901059759 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((9223372036854775808 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((9221120237041090560 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 398)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) (⟨((256 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 233)).toBits ^^^ z)), ((137 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((1 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((669871887361 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 668)).toBits ^^^ z)), ((72 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) (⟨((18155186815065443949 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 795)).toBits ^^^ z)), ((124 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((3086628 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((11137056 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 201100107259044)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) (⟨((7 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 75)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((367992 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((196821273342297520 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((178 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) (⟨((9218868437227405312 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z)), ((170 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((9223372036854775808 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((260591654850665 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((68 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) (⟨((4607182418800017408 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2930111619)).toBits ^^^ z)), ((133 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q) ((4622326375687816912 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f0: {((f0 (⟨((201 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 2)).toBits ^^^ z)), ((3 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) (⟨((37366955686296 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((161 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q) ((255 : UInt64) ^^^ z)).toList.map fun p => (p.1, p.2.toBits))}"
  IO.println s!"f1: {f1 ((4294967295 : UInt64) ^^^ z) (true != (z == 7)) (#[(⟨((7613260956314191769 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 590)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) ((718606734966 : USize) ^^^ z.toUSize) ((18442240474082181120 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((10485163048452643814 : UInt64) ^^^ z) (false != (z == 7)) (#[(⟨((763129761381 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((11 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q), (⟨((51015923723504 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 676)).toBits ^^^ z)), ((73 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((18442240474082181120 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z)), ((175 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) ((7 : USize) ^^^ z.toUSize) ((31506457916486625 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((221755185264158 : UInt64) ^^^ z) (false != (z == 7)) (#[] : Array Q) ((107873884558400 : USize) ^^^ z.toUSize) ((2580098189 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((255 : UInt64) ^^^ z) (false != (z == 7)) (#[(⟨((43015988313347204 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 9448568707982068802)).toBits ^^^ z)), ((143 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) ((13409683 : USize) ^^^ z.toUSize) ((39624477429177572 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((14803004 : UInt64) ^^^ z) (true != (z == 7)) (#[(⟨((485841792 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((78 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)] : Array Q) ((255 : USize) ^^^ z.toUSize) ((8749069 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((9221120237041090560 : UInt64) ^^^ z) (true != (z == 7)) (#[(⟨((2 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((118 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((4845873199050653696 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 286)).toBits ^^^ z)), ((217 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) ((160986270692614 : USize) ^^^ z.toUSize) ((54626712689567 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((252135028 : UInt64) ^^^ z) (true != (z == 7)) (#[(⟨((950777575432 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((255 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((4282240378675387814 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((185 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 826)).toBits ^^^ z)), ((93 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) ((1085145772 : USize) ^^^ z.toUSize) ((4294967295 : UInt64) ^^^ z)}"
  IO.println s!"f1: {f1 ((1 : UInt64) ^^^ z) (true != (z == 7)) (#[(⟨((15861748222232825614 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z)), ((219 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q), (⟨((7 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3937931965150770)).toBits ^^^ z)), ((150 : UInt8) ^^^ z.toUInt8), (true != (z == 7))⟩ : Q)] : Array Q) ((12 : USize) ^^^ z.toUSize) ((4294967295 : UInt64) ^^^ z)}"
  let r ← IO.mkRef ((((2 : UInt64) ^^^ z), (Float.ofBits (((3.0e-2 : Float)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((255 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((7630792181410604 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).1, (← f2 ((7630792181410604 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((11386141 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).1, (← f2 ((4845873199050653696 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((9223372036854775808 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 505)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((354275235372 : UInt64) ^^^ z) r c "boom" ((({} : Std.HashMap UInt64 UInt64).insert ((256 : UInt64) ^^^ z) ((95 : UInt64) ^^^ z)).insert ((567987239046 : UInt64) ^^^ z) ((2745826 : UInt64) ^^^ z))).1, (← f2 ((354275235372 : UInt64) ^^^ z) r c "boom" ((({} : Std.HashMap UInt64 UInt64).insert ((256 : UInt64) ^^^ z) ((95 : UInt64) ^^^ z)).insert ((567987239046 : UInt64) ^^^ z) ((2745826 : UInt64) ^^^ z))).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((9045705 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 823)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((5644713024055847 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((1866869230 : UInt64) ^^^ z) r c "boom" ((({} : Std.HashMap UInt64 UInt64).insert ((71641029361851248 : UInt64) ^^^ z) ((15051190133487374418 : UInt64) ^^^ z)).insert ((18446744073709551615 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z))).1, (← f2 ((1866869230 : UInt64) ^^^ z) r c "boom" ((({} : Std.HashMap UInt64 UInt64).insert ((71641029361851248 : UInt64) ^^^ z) ((15051190133487374418 : UInt64) ^^^ z)).insert ((18446744073709551615 : UInt64) ^^^ z) ((18446744073709551615 : UInt64) ^^^ z))).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((0 : UInt64) ^^^ z), (Float.ofBits (((7.125 : Float)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((216 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((71 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).1, (← f2 ((71 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((169 : UInt64) ^^^ z), (Float.ofBits (((0.0 : Float)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((28951 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((9218868437227405312 : UInt64) ^^^ z) r c "boom" (({} : Std.HashMap UInt64 UInt64).insert ((78132307353038 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z))).1, (← f2 ((9218868437227405312 : UInt64) ^^^ z) r c "boom" (({} : Std.HashMap UInt64 UInt64).insert ((78132307353038 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z))).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((224 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 82107749565839)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((15528100 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((30675 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).1, (← f2 ((30675 : UInt64) ^^^ z) r c "boom" ({} : Std.HashMap UInt64 UInt64)).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((((18446744073709551615 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 13830554455654793216)).toBits ^^^ z))) : UInt64 × Float)
  let c ← IO.mkRef ((177211845181063 : UInt64) ^^^ z)
  try IO.println s!"f2: {((← f2 ((2 : UInt64) ^^^ z) r c "boom" (((({} : Std.HashMap UInt64 UInt64).insert ((26008391295741223 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z)).insert ((11633564 : UInt64) ^^^ z) ((64 : UInt64) ^^^ z)).insert ((5269644 : UInt64) ^^^ z) ((8359118 : UInt64) ^^^ z))).1, (← f2 ((2 : UInt64) ^^^ z) r c "boom" (((({} : Std.HashMap UInt64 UInt64).insert ((26008391295741223 : UInt64) ^^^ z) ((3 : UInt64) ^^^ z)).insert ((11633564 : UInt64) ^^^ z) ((64 : UInt64) ^^^ z)).insert ((5269644 : UInt64) ^^^ z) ((8359118 : UInt64) ^^^ z))).2.toBits)}"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {((← r.get).1, (← r.get).2.toBits)} cell {← c.get}"
  let r ← IO.mkRef ((247 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((10825146461642838647 : UInt64) ^^^ z) r c "boom" ("" : String) (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((106 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((48859 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((0 : UInt64) ^^^ z) r c "boom" ("k\n\"" : String) (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((0 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((8040928267152920928 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((260021627202036 : UInt64) ^^^ z) r c "boom" ("héllo" : String) (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((0 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((1719745186 : UInt64) ^^^ z) r c "boom" ("😀 x" : String) (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((85 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((3095161177 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((7733515863811867390 : UInt64) ^^^ z) r c "boom" ("😀 x" : String) (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((86 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" ("??/" : String) (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((145 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((2836592998 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((5494325 : UInt64) ^^^ z) r c "boom" ("a" : String) (false != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ((242 : UInt8) ^^^ z.toUInt8)
  let c ← IO.mkRef ((11756779 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((2062694661 : UInt64) ^^^ z) r c "boom" ("??/" : String) (true != (z == 7))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
