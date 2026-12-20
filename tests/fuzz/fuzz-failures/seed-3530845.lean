-- decls: f0 f1 f2 f3 f4 hApp hAppF hFirst hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ
import Std.Data.HashMap
structure Pt where
  a : UInt64
  b : Float
  c : UInt8
  n : Nat
  deriving Inhabited
structure Q where
  a : UInt64
  b : Float
  c : UInt8
  d : Bool
  deriving Inhabited
structure V where
  x : Float32
  n : Int32
  s : Int8
  w : UInt16
deriving Inhabited
structure W where
  i : Int
  k : UInt64
  j : Int
deriving Inhabited
structure E where
  a : Nat
  s : String
  c : Nat
deriving Inhabited
def E.show (e : E) : String := s!"E {e.a} {e.s} {e.c}"
structure SO where
  o : Option String
  k : Nat
deriving Inhabited
def SO.show (p : SO) : String := s!"SO {p.o} {p.k}"
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!"Pt {p.a} {p.b.toBits} {p.c} {p.n}"
def Q.show (q : Q) : String := s!"Q {q.a} {q.b.toBits} {q.c} {q.d}"
def V.show (v : V) : String := s!"V {v.x.toBits} {v.n} {v.s} {v.w}"
def W.show (w : W) : String := s!"W {w.i} {w.k} {w.j}"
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
def hFirst : List (UInt64 → Option UInt64) → UInt64 → UInt64
  | [], x => x
  | f :: fs, x => match f x with
    | some y => y
    | none => hFirst fs x
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
@[noinline] def hMkFn2 (a : UInt64) (s : String) : HFn := if a % 2 == 0 then ⟨fun x => x + a, s⟩ else ⟨fun x => x ^^^ (a + s.length.toUInt64), s⟩
instance : Inhabited HFn := ⟨⟨id, ""⟩⟩
def hFnTab : Array HFn := #[⟨(· + 7), "t"⟩, ⟨fun x => x * 3 + 1, "uu"⟩]
@[noinline] def hRunAll (hs : List HFn) (x : UInt64) : UInt64 := hs.foldl (fun acc h => h.f acc + h.s.length.toUInt64) x
@[noinline] def hAppI (f : Int → Int) (x : Int) : Int := f (f x)
@[noinline] def hIntLib (a : Int) (n : UInt64) : Int :=
  Int.ofNat (toString a).length + Int.ofNat (hash a).toNat % 1000 + a ^ (n % 4).toNat + Int.ofNat a.toNat + (a >>> (n % 70).toNat)
@[noinline] partial def sNear (n i : Nat) (acc : UInt64) : UInt64 :=
  if i < n then sNear n (i + 1) (acc * 31 + i.toUInt64) else acc
@[noinline] def hNear (n k : Nat) : UInt64 := sNear n (n - k % 5) 0
@[noinline] partial def sAff (a : Array UInt64) (n i : Nat) (acc : UInt64) : UInt64 :=
  if i < n % 9 then sAff a n (i + 1) (acc + a[2 * i + 1]! + a[i + 3]!) else acc
@[noinline] partial def sSize (a : Array UInt64) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then sSize a (i + 1) (acc * 3 + a[i + 1]! + a[i]!) else acc
@[noinline] def hRange (a : Array UInt64) (s n st : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  if st % 2 == 0 then
    for i in [s:s + n % 7] do acc := acc * 3 + a[i]! + i.toUInt64
  else
    for i in [s:s + n % 7:2] do acc := acc * 3 + a[i]! + i.toUInt64
  return acc
@[noinline] def hRangeB (a : ByteArray) (n : Nat) : UInt8 := Id.run do
  let mut acc : UInt8 := 0
  for i in [0:n % 10] do acc := acc + a[i]! + a[i + 1]!
  return acc
@[noinline] partial def sShare (a : Array UInt64) (i n : Nat) (keep : Array UInt64) : UInt64 :=
  if i < n % 10 then sShare (a.set! (i + n % 3) (a[i]! + 1)) (i + 1) n (if i == n % 4 then a else keep)
  else a.foldl (· + ·) 0 * 7 + keep.foldl (· + ·) 0
@[noinline] partial def sPair (a : Array UInt64) (i n : Nat) (p : UInt64 × Float) : UInt64 × Float :=
  if i < n % 8 then sPair a (i + 1) n (p.1 + a[i]!, p.2 * 1.5 + a[i]!.toFloat) else p
@[noinline] partial def sPN (i n : Nat) (p : Nat × Nat) : Nat :=
  if i < n % 10 then sPN (i + 1) n (p.1 + i, p.2 * n + p.1) else p.1 + p.2
@[noinline] partial def sPts (a : Array Pt) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then sPts a (i + 1) (acc + a[i]!.a + a[i]!.n.toUInt64) else acc
@[noinline] partial def sPtsSet (a : Array Pt) (i : Nat) (d : UInt64) : Array Pt :=
  if i < a.size then sPtsSet (a.set! i { a[i]! with a := a[i]!.a + d }) (i + 1) d else a

@[noinline] partial def hCnt (n i acc : Nat) : Nat :=
  if i < n % 12 then hCnt n (i + 1) (acc + i * n) else acc
@[noinline] partial def hBump (a : Array (Nat × Nat)) (i x : Nat) : Array (Nat × Nat) :=
  if i < a.size then hBump (a.set! i (a[i]!.1 % 1000 + x, a[i]!.2 / 2)) (i + 1) (x * 65536 + 1) else a
inductive U where
  | nil | txt (s : String) (n : Nat) | pt (q : Pt)
  deriving Inhabited
def U.show : U → String
  | .nil => "z" | .txt s n => s!"s {s} {n}" | .pt q => s!"p {q.show}"
structure HS where
  o : Option UInt64
  e : Except String UInt64
  k : UInt64
  deriving Inhabited
def HS.show (h : HS) : String := s!"HS {h.o} {h.e} {h.k}"
@[noinline] def hvFind (a : Array UInt64) (k : UInt64) : Option UInt64 := Id.run do
  for v in a do
    if v % 5 == k % 5 then return some v
  return none
@[noinline] def hvBest (a : Array UInt64) (k : UInt64) (b0 : Option Nat) : Option Nat := Id.run do
  let mut best := b0
  for v in a do
    if v == k then break
    match best with
    | some b => if v.toNat % 100 > b % 100 then best := some v.toNat
    | none => best := some v.toNat
  return best
@[noinline] def hvFirstS (a : Array (String × Nat)) (n : Nat) : Except String String := do
  let mut acc := ""
  for p in a do
    if p.2 == n then throw s!"hit {p.1}"
    if acc.length > 12 then return acc
    acc := acc ++ p.1
  return acc
@[noinline] def hvClass (x : UInt64) (s : String) (q : Pt) : U :=
  match x % 3 with | 0 => .nil | 1 => .txt s x.toNat | _ => .pt q
@[noinline] def hvULoop (u0 : U) (n : UInt64) : U := Id.run do
  let mut u := u0
  for i in [0:(n % 6).toNat] do
    u := match u with
      | .nil => .txt "" i
      | .txt s k => if k > 3 then .pt ⟨k.toUInt64, 0.5, 1, k⟩ else .txt (s ++ "a") (k + i)
      | .pt q => if q.a % 2 == 0 then .nil else .pt { q with a := q.a + 1, n := q.n + i }
  return u
abbrev HM := StateT (Array UInt64) (Except String)
@[noinline] def hvStep (x : UInt64) : HM UInt64 := do
  let a ← get
  if x % 7 == 3 then throw s!"bad {x}"
  set (a.push x)
  return x + a.size.toUInt64
@[noinline] def hvLoopM (n x : UInt64) : HM UInt64 := do
  let mut s := 0
  for i in [0:(n % 6).toNat] do s := s + (← hvStep (x + i.toUInt64))
  return s
@[noinline] def hvRunM (a : Array UInt64) (n x : UInt64) : Except String (UInt64 × Array UInt64) := (hvLoopM n x).run a
abbrev HMQ := StateT Q (Except String)
@[noinline] def hvStepQ (x : UInt64) : HMQ (Option UInt64) := do
  let q ← get
  if q.a + x == 5 then throw "five"
  set { q with a := q.a + x, d := !q.d }
  return if q.d then some (q.a * x) else none
@[noinline] def hvLoopQ (n x : UInt64) : HMQ (Option UInt64) := do
  let mut r : Option UInt64 := none
  for i in [0:(n % 5).toNat] do
    match ← hvStepQ (x + i.toUInt64) with
    | some v => r := some (v + r.getD 0)
    | none => pure ()
  return r
@[noinline] def hvRunQ (q : Q) (n x : UInt64) : Except String (Option UInt64 × Q) := (hvLoopQ n x).run q
@[noinline] def hlEx (e : Except String UInt64) (x : UInt64) : Except String UInt64 := e.map (· + x)
@[noinline] def hlU (u : U) : U := match u with | .txt s n => .txt (s.push 'u') (n + 1) | u => u
@[noinline] def hlOptS (o : Option String) : Option String := o.map (· ++ "L")
@[noinline] def hlHS (h : HS) (x : UInt64) : HS := { h with o := h.o.map (· + x), k := h.k ^^^ x }
set_option linter.unusedVariables false
@[noinline] def f0 (x : UInt64) (r : IO.Ref ByteArray) (cell : IO.Ref UInt64) (msg : String)  : IO ByteArray := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    let v0 : Float32 := ((129 : USize)).toFloat32
    let v1 : Int := (if (if ((36391 : UInt16) < (23695 : UInt16)) then (((302603069 : UInt32)).toInt32 == ((131 : UInt32)).toInt32) else (if false then false else false)) then (Int.fdiv (if true then (-7 : Int) else (4611686018427387904 : Int)) (Int.emod ((1000000007 : Int) + Int.ofNat ((1 : UInt8)).toNat) (-18446744073709551616 : Int))) else (((((10087398723559578276 : UInt64)).toInt64 <<< ((9218868437227405312 : UInt64)).toInt64)).toInt))
    r.set (((ByteArray.emptyWithCapacity 4).push (((3651 : UInt16)).toUInt8 * (if false then (0 : UInt8) else (0 : UInt8)))))
    if ((if ((65535 : UInt64) == i) then true else (if false then false else true))) && i % 5 == 0 then throw (IO.userError msg)
    cell.modify (· + ((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match ((hlOptS (some ("héllo" : String) : Option String))) with | some p => p.length | none => 5) : Nat)) i)))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (a0 : (List UInt64)) (a1 : Nat) : Bool :=
  let v0 : USize := ((if ((2479398745 : UInt32) <= (176659665 : UInt32)) then (345428104050 : UInt64) else (((⟨(65535 : UInt64), (Float.ofBits 29272), (16 : UInt8), false⟩ : Q)).a))).toUSize
  let v1 : (Option Nat) := ((hvBest ((((#[(0 : UInt64), (70497972526184287 : UInt64)] : Array UInt64))).pop) (if false then ((63559580137134949 : UInt64) <<< (3949662 : UInt64)) else ((445842229 : UInt64) ^^^ (3022113558481775 : UInt64))) ((((some a1 : Option Nat)) <|> (none : Option Nat)))))
  (if (if (((74 : UInt8)).toInt8 <= ((92 : UInt8)).toInt8) then (if false then true else true) else true) then ((((205 : UInt8)).toInt8).toFloat == (if true then (Float.ofNat 868) else (Float.ofNat 418))) else ((if true then (-1 : Int) else (9223372036854775808 : Int)) < (if true then (-9223372036854775807 : Int) else (18446744073709551616 : Int))))

@[noinline] def f2 (x : UInt64) (r : IO.Ref (List UInt64)) (cell : IO.Ref UInt64) (msg : String)  : IO (List UInt64) := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + ((let sh := (if false then (Except.ok (4294967295 : UInt64) : Except String UInt64) else (Except.ok (9221120237041090560 : UInt64) : Except String UInt64)); (match hlEx sh ((Float32.ofNat 712)).toUInt64 with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1))))
    if ((if true then (((784 : Nat) == (204 : Nat))) else ((0.0 : Float32) <= (Float32.ofNat 252)))) && i % 5 == 0 then throw (IO.userError msg)
    r.modify fun acc => ((((if (if false then false else false) then (((([(17 : UInt64), (1537555994 : UInt64)] : List UInt64)).mergeSort (fun (lv lw : UInt64) => let m : UInt64 := (14101433050915296378 : UInt64) + 1; lv % m ≤ lw % m))) else ((acc).reverse))).flatMap fun (lv : UInt64) => ((List.range (lv % 5).toNat).filter (· % 2 == 0)).map (fun (lw : Nat) => lw.toUInt64 + ((((((acc ++ ([] : List UInt64)))).map (· + ((hSumA (#[(61026 : UInt64), (42692877 : UInt64), (9221120237041090560 : UInt64)] : Array UInt64) (1180591620717411303424 + 859 : Nat) 0)))).foldl (fun (lc lv : UInt64) => lc + ((if false then (#[(13987188725547554486 : UInt64), (9218868437227405312 : UInt64)] : Array UInt64) else (#[(9221120237041090560 : UInt64), (0 : UInt64)] : Array UInt64)))[lv.toNat % (((if false then (#[(13987188725547554486 : UInt64), (9218868437227405312 : UInt64)] : Array UInt64) else (#[(9221120237041090560 : UInt64), (0 : UInt64)] : Array UInt64))).size + 1)]!) (0 : UInt64))))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f3 (x : UInt64) (r : IO.Ref Nat) (cell : IO.Ref UInt64) (msg : String) (a0 : (Except String (Option UInt64))) : IO Nat := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + (i &&& i))
    if ((f1 ([(18442240474082181120 : UInt64), (1 : UInt64), (18446744073709551615 : UInt64)] : List UInt64) (if true then (1180591620717411303424 + 541 : Nat) else (55 : Nat)))) && i % 5 == 2 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : (Array Int64) := (((#[((10296169651745507999 : UInt64)).toInt64] : Array Int64)).set! ((((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match ((hvBest (#[(214360558141 : UInt64), (1534207202 : UInt64), (2 : UInt64)] : Array UInt64) i (some (1180591620717411303424 + 928 : Nat) : Option Nat))) with | some p => p | none => 5) : Nat)) ((if ((([] : List UInt64)).map (· + i)).all (fun (lv : UInt64) => lv % 7 != 3) then (1 : UInt64) else 0))))) % 8).toNat (((#[] : Array Int64))[(((if false then i else i)) % 8).toNat]!))
    let v1 : Float32 := ((if ((50926 : UInt16) != (5804 : UInt16)) then (0 : UInt16) else ((8628 : UInt16) ^^^ (2 : UInt16)))).toFloat32
    r.set acc
  try
    let v ← r.get
    if (← cell.get) % 3 == 1 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f4 (a0 : Float32) : (Option Nat) :=
  let v0 : UInt64 := ((({ ({ (⟨(64666929030555937 : UInt64), (Float.ofBits 2), (3 : UInt8), (1180591620717411303424 + 569 : Nat)⟩ : Pt) with n := (1180591620717411303424 + 746 : Nat) }) with a := ((hApp (hAdd3 (13830554455654793216 : UInt64) (1 : UInt64)) (13712234 : UInt64))) })).a)
  let v1 : U := ((match U.nil with | .txt s n => U.txt (s ++ "!") (n + 1) | .pt q => U.pt { q with a := q.a + 1 } | x => x))
  (((((((if false then (#[(255 : UInt64), (61200 : UInt64), (255 : UInt64)] : Array UInt64) else (#[(9223372036854775808 : UInt64), (9221120237041090560 : UInt64), (4845873199050653696 : UInt64)] : Array UInt64))).push (v0 / v0)))[((if (a0 < a0) then (175 : UInt64) else (if false then (12683655252 : UInt64) else v0)) % 8).toNat]?).map (fun (lv : UInt64) => lv.toNat)))

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef ((ByteArray.emptyWithCapacity 4).push ((68 : UInt8) ^^^ z.toUInt8))
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef (ByteArray.emptyWithCapacity 4)
  let c ← IO.mkRef ((17042536029877710 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((21067204245277153 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef (((ByteArray.emptyWithCapacity 4).push ((0 : UInt8) ^^^ z.toUInt8)).push ((203 : UInt8) ^^^ z.toUInt8))
  let c ← IO.mkRef ((60662402555812433 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((41956133533338827 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef ((((ByteArray.emptyWithCapacity 4).push ((233 : UInt8) ^^^ z.toUInt8)).push ((255 : UInt8) ^^^ z.toUInt8)).push ((63 : UInt8) ^^^ z.toUInt8))
  let c ← IO.mkRef ((66306577177794882 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((54695865680190672 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef (ByteArray.emptyWithCapacity 4)
  let c ← IO.mkRef ((245806868170803 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((22419068618747716 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef (((ByteArray.emptyWithCapacity 4).push ((252 : UInt8) ^^^ z.toUInt8)).push ((0 : UInt8) ^^^ z.toUInt8))
  let c ← IO.mkRef ((13762354 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((191759153764451 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef (ByteArray.emptyWithCapacity 4)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((18965598593623199 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  let r ← IO.mkRef (ByteArray.emptyWithCapacity 4)
  let c ← IO.mkRef ((9221120237041090560 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((9218868437227405312 : UInt64) ^^^ z) r c "boom" ).toList}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).toList} cell {← c.get}"
  IO.println s!"f1: {f1 ([] : List UInt64) (137 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([((13693605026170216051 : UInt64) ^^^ z), ((18446744073709551615 : UInt64) ^^^ z), ((728489 : UInt64) ^^^ z)] : List UInt64) (400 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([] : List UInt64) (1180591620717411303424 + 923 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([((18442240474082181120 : UInt64) ^^^ z), ((396389854 : UInt64) ^^^ z)] : List UInt64) (977 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([((11242170767965360602 : UInt64) ^^^ z), ((167 : UInt64) ^^^ z)] : List UInt64) (1180591620717411303424 + 823 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([((9218868437227405312 : UInt64) ^^^ z)] : List UInt64) (31 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([((9223372036854775808 : UInt64) ^^^ z), ((498205901113 : UInt64) ^^^ z), ((927966400882 : UInt64) ^^^ z)] : List UInt64) (1180591620717411303424 + 843 + z.toNat : Nat)}"
  IO.println s!"f1: {f1 ([((13830554455654793216 : UInt64) ^^^ z), ((22034 : UInt64) ^^^ z)] : List UInt64) (1180591620717411303424 + 349 + z.toNat : Nat)}"
  let r ← IO.mkRef ([((291558554283 : UInt64) ^^^ z), ((62 : UInt64) ^^^ z), ((61560338734913 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((1062805121660 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((3776 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((65535 : UInt64) ^^^ z), ((2 : UInt64) ^^^ z), ((159 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((0 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((30955 : UInt64) ^^^ z), ((4264223125 : UInt64) ^^^ z), ((4607182418800017408 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((65535 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((10429655896391394596 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((2890039 : UInt64) ^^^ z), ((0 : UInt64) ^^^ z), ((187555056477295 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((8805963172195010 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((9223372036854775808 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((130 : UInt64) ^^^ z), ((7 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((255 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((21636 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((18442240474082181120 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((5614 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((7 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((11997547 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((7700 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((9221120237041090560 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef ([((3653394674 : UInt64) ^^^ z)] : List UInt64)
  let c ← IO.mkRef ((51 : UInt64) ^^^ z)
  try IO.println s!"f2: {← f2 ((18446744073709551615 : UInt64) ^^^ z) r c "boom" }"
  catch e => IO.println s!"f2: caught {e}"
  IO.println s!"f2: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (243 + z.toNat : Nat)
  let c ← IO.mkRef ((5366114948705002946 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((4054818247 : UInt64) ^^^ z) r c "boom" (Except.ok (some ((9218868437227405312 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (485 + z.toNat : Nat)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((2874703 : UInt64) ^^^ z) r c "boom" (Except.ok (some ((33091 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (818 + z.toNat : Nat)
  let c ← IO.mkRef ((46727750035281530 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((48510 : UInt64) ^^^ z) r c "boom" (Except.ok (some ((1865457179 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (1180591620717411303424 + 45 + z.toNat : Nat)
  let c ← IO.mkRef ((15549 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((522676783169 : UInt64) ^^^ z) r c "boom" (Except.ok (none : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (177 + z.toNat : Nat)
  let c ← IO.mkRef ((17888704264162385 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((1 : UInt64) ^^^ z) r c "boom" (Except.ok (some ((9221120237041090560 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (569 + z.toNat : Nat)
  let c ← IO.mkRef ((9218868437227405312 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((11684672557053710 : UInt64) ^^^ z) r c "boom" (Except.ok (some ((13830554455654793216 : UInt64) ^^^ z) : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (766 + z.toNat : Nat)
  let c ← IO.mkRef ((1 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((514514055476 : UInt64) ^^^ z) r c "boom" (Except.error ("héllo" : String) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  let r ← IO.mkRef (1180591620717411303424 + 472 + z.toNat : Nat)
  let c ← IO.mkRef ((39 : UInt64) ^^^ z)
  try IO.println s!"f3: {← f3 ((2 : UInt64) ^^^ z) r c "boom" (Except.ok (none : Option UInt64) : Except String (Option UInt64))}"
  catch e => IO.println s!"f3: caught {e}"
  IO.println s!"f3: ref {← r.get} cell {← c.get}"
  IO.println s!"f4: {f4 (Float32.ofBits (((3.0e-2 : Float32)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((Float32.ofNat 492)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((Float32.ofBits 7094101)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((Float32.ofBits 2580605766)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((7.125 : Float32)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((Float32.ofBits 3611996304)).toBits ^^^ z.toUInt32))}"
  IO.println s!"f4: {f4 (Float32.ofBits (((Float32.ofBits 2133301758)).toBits ^^^ z.toUInt32))}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
