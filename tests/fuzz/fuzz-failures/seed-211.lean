-- decls: f0 f1 f2 f3 hApp hAppF hFirst hGo hGo2 hvFind hvBest hvFirstS hvClass hvULoop hvStep hvLoopM hvRunM hvStepQ hvLoopQ hvRunQ hlBumpN hlInsN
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
inductive HNode where
  | ch (c : UInt64) | back (n : HNode) | seq (a b : HNode)
abbrev HCaps := Array (Option (Nat × Nat))
mutual
partial def hGo (s : Array UInt64) (n : HNode) (i : Nat) (acc : HCaps) (k : Nat → HCaps → Option (Nat × HCaps)) : Option (Nat × HCaps) :=
  match n with
  | .ch c => match s[i]? with
    | some x => if x % 4 == c % 4 then k (i + 1) (acc.push (some (i, x.toNat % 16))) else none
    | none => none
  | .back b =>
    match (List.range (i + 1)).findSome? fun d => hGo s b (i - d) acc fun j c => if j == i then some (j, c) else none with
    | some (_, c) => k i c
    | none => none
  | .seq a b => hGo2 s a b i acc k
partial def hGo2 (s : Array UInt64) (a b : HNode) (i : Nat) (acc : HCaps) (k : Nat → HCaps → Option (Nat × HCaps)) : Option (Nat × HCaps) :=
  hGo s a i acc fun j c => hGo s b j c k
end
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
def hlBumpN : List Nat → List Nat
  | [] => []
  | x :: xs => (if x % 7 == 3 then x else x + 1) :: hlBumpN xs
def hlInsN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: hlInsN x ys
@[noinline] def hlHS (h : HS) (x : UInt64) : HS := { h with o := h.o.map (· + x), k := h.k ^^^ x }
set_option linter.unusedVariables false
@[noinline] def f0 (x : UInt64) (r : IO.Ref U) (cell : IO.Ref UInt64) (msg : String) (a0 : USize) (a1 : Bool) : IO U := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    let acc ← r.get
    r.set ((U.txt (if (((59 : UInt8)).toInt8 <= ((147 : UInt8)).toInt8) then ((("??/" : String)).push 'é') else ((("😀 x" : String)).push 'é')) (158 : Nat)))
    if ((if (((154 : UInt8)).toInt8 <= ((240 : UInt8)).toInt8) then a1 else ((("??/" : String) == ("" : String))))) && i % 5 == 5 then throw (IO.userError msg)
    cell.modify (· + (if a1 then (((#[] : Array UInt64))[((i) % 8).toNat]!) else ((match (Except.ok (some (748399177470 : UInt64) : Option UInt64) : Except String (Option UInt64)) with | .ok (some v) => v + i | .ok none => i | .error s => s.length.toUInt64))))
  try
    let v ← r.get
    if (← cell.get) % 3 == 0 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f1 (x : UInt64) (r : IO.Ref Q) (cell : IO.Ref UInt64) (msg : String)  : IO Q := do
  for j in [0:(x % 12).toNat] do
    let i : UInt64 := j.toUInt64
    cell.modify (· + i)
    if (false) && i % 5 == 5 then throw (IO.userError msg)
    let acc ← r.get
    let v0 : UInt32 := ((4021232526 : UInt32) + (if ((2 : UInt64) != i) then ((14538914 : UInt32) % (3420274491 : UInt32)) else (i).toUInt32))
    r.set ({ ((match hvRunQ (⟨(13830554455654793216 : UInt64), (Float.ofBits 4294967295), (8 : UInt8), false⟩ : Q) (if false then i else (148054509002745 : UInt64)) ((hApp (fun (lv : UInt64) => match (U.pt (⟨(4607182418800017408 : UInt64), (3.0e-2 : Float), (185 : UInt8), (1180591620717411303424 + 180 : Nat)⟩ : Pt)) with | .nil => lv | .txt s _ => lv + s.length.toUInt64 | .pt q => lv ^^^ q.a) (419691802439 : UInt64))) with | .ok (_, q) => q | .error e => ⟨e.length.toUInt64, 0.5, 2, true⟩)) with a := (if false then (((((1037827789592 : UInt64), (Float.ofBits 68)) : UInt64 × Float)).1) else ((hRun (hFnTab[((226 : UInt64)).toNat % 2]!) (18134438177861771012 : UInt64)))) })
  try
    let v ← r.get
    if (← cell.get) % 3 == 2 then throw (IO.userError msg)
    return v
  catch _ => r.get

@[noinline] def f2 (a0 : (Nat × Nat)) : UInt32 :=
  let v0 : (Array Q) := (#[] : Array Q)
  (if (((0 : UInt32)).toInt32 == (((3325596864 : UInt32)).toInt32 - ((30367 : UInt32)).toInt32)) then ((if true then (0 : UInt32) else (4123068915 : UInt32)) % (if false then (919803180 : UInt32) else (4294967295 : UInt32))) else (if (if false then true else true) then ((706213220 : USize)).toUInt32 else (if true then (0 : UInt32) else (0 : UInt32))))

@[noinline] def f3 (a0 : Int16) : UInt16 :=
  let v0 : (Array (UInt64 × Float)) := (((#[] : Array (UInt64 × Float))).set! ((((hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 ((match (if false then (some (⟨(29 : UInt64), (2.5 : Float), (128 : UInt8), false⟩ : Q) : Option Q) else (none : Option Q)) with | some p => p.a.toNat | none => 5) : Nat)) ((hRun (hMkFn (3 : UInt64) ("a" : String)) (3 : UInt64)))))) % 8).toNat (((((((((9787298104444511273 : UInt64), (7.125 : Float)) : UInt64 × Float)).1 + (71374481525342 : UInt64), ((((9787298104444511273 : UInt64), (7.125 : Float)) : UInt64 × Float)).2))).1 + ((match hGo (#[] : Array UInt64) (.seq (.ch (9218868437227405312 : UInt64)) (.seq (.back (.ch (9218868437227405312 : UInt64))) (.ch (369222878 : UInt64)))) 0 #[] (fun lj lc => some (lj, lc)) with | some (lj, lc) => lj.toUInt64 + lc.foldl (fun (la : UInt64) (lo : Option (Nat × Nat)) => match lo with | some (lx, ly) => la * 3 + Nat.toUInt64 (lx + ly) | none => la) 0 | none => 7)), (((((((9787298104444511273 : UInt64), (7.125 : Float)) : UInt64 × Float)).1 + (71374481525342 : UInt64), ((((9787298104444511273 : UInt64), (7.125 : Float)) : UInt64 × Float)).2))).2)))
  let v1 : UInt16 := (10835 : UInt16)
  let v2 : (Std.HashMap UInt64 UInt64) := (({} : Std.HashMap UInt64 UInt64))
  (((if false then (183 : USize) else (18446744073709551615 : USize))).toUInt16 &&& ((v1 % v1) <<< (v1 <<< v1)))

def run (z : UInt64) : IO Unit := do
  let r ← IO.mkRef (U.txt ("héllo" : String) (1180591620717411303424 + 586 + z.toNat : Nat))
  let c ← IO.mkRef ((10461398921534460269 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" ((2 : USize) ^^^ z.toUSize) (false != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((9118588827765117476 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((23658273163932322 : UInt64) ^^^ z) r c "boom" ((12571304013986164985 : USize) ^^^ z.toUSize) (true != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((3 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 98)).toBits ^^^ z)), ((68 : UInt8) ^^^ z.toUInt8), (105 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((2418317624 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((212 : UInt64) ^^^ z) r c "boom" ((1 : USize) ^^^ z.toUSize) (false != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((15202844 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((42974 : UInt64) ^^^ z) r c "boom" ((212 : USize) ^^^ z.toUSize) (false != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((18010 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((18442240474082181120 : UInt64) ^^^ z) r c "boom" ((2 : USize) ^^^ z.toUSize) (false != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.txt ("" : String) (1180591620717411303424 + 511 + z.toNat : Nat))
  let c ← IO.mkRef ((9218868437227405312 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((85589238998757 : UInt64) ^^^ z) r c "boom" ((954563262 : USize) ^^^ z.toUSize) (true != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef U.nil
  let c ← IO.mkRef ((7 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((690930135336 : UInt64) ^^^ z) r c "boom" ((176 : USize) ^^^ z.toUSize) (true != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (U.pt (⟨((7 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((196 : UInt8) ^^^ z.toUInt8), (912 + z.toNat : Nat)⟩ : Pt))
  let c ← IO.mkRef ((276104024 : UInt64) ^^^ z)
  try IO.println s!"f0: {(← f0 ((6238447151044 : UInt64) ^^^ z) r c "boom" ((3325971377813921102 : USize) ^^^ z.toUSize) (true != (z == 7))).show}"
  catch e => IO.println s!"f0: caught {e}"
  IO.println s!"f0: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((9236259 : UInt64) ^^^ z), (Float.ofBits (((1.0e10 : Float)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((138519107442076 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((5340719281923812 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((15100672 : UInt64) ^^^ z), (Float.ofBits (((Float.ofNat 231)).toBits ^^^ z)), ((19 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((3 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((240 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((3116954 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 71)).toBits ^^^ z)), ((2 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((18442240474082181120 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((4607182418800017408 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((0 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 1718048854)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((85739870299498 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((15808001259506069 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((104 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((1 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((2 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((3353803122 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((1587776581178995720 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 3)).toBits ^^^ z)), ((0 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((86728363414041 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((60858 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((238 : UInt64) ^^^ z), (Float.ofBits (((Float.ofBits 39419195997695900)).toBits ^^^ z)), ((119 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((4607182418800017408 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((73 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  let r ← IO.mkRef (⟨((2 : UInt64) ^^^ z), (Float.ofBits (((2.5 : Float)).toBits ^^^ z)), ((155 : UInt8) ^^^ z.toUInt8), (false != (z == 7))⟩ : Q)
  let c ← IO.mkRef ((47771620117161 : UInt64) ^^^ z)
  try IO.println s!"f1: {(← f1 ((195115684175617 : UInt64) ^^^ z) r c "boom" ).show}"
  catch e => IO.println s!"f1: caught {e}"
  IO.println s!"f1: ref {(← r.get).show} cell {← c.get}"
  IO.println s!"f2: {f2 (((1180591620717411303424 + 83 + z.toNat : Nat), (1180591620717411303424 + 953 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((621 + z.toNat : Nat), (117 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((1180591620717411303424 + 949 + z.toNat : Nat), (282 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((856 + z.toNat : Nat), (57 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((564 + z.toNat : Nat), (390 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((258 + z.toNat : Nat), (372 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((1180591620717411303424 + 971 + z.toNat : Nat), (937 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f2: {f2 (((36 + z.toNat : Nat), (712 + z.toNat : Nat)) : Nat × Nat)}"
  IO.println s!"f3: {f3 (((57479 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((46141 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((0 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((132 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((1 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((256 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((39021 : UInt16) ^^^ z.toUInt16)).toInt16}"
  IO.println s!"f3: {f3 (((179 : UInt16) ^^^ z.toUInt16)).toInt16}"
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run z
  let a ← liveBlocks
  run z
  let b ← liveBlocks
  IO.println s!"leak {(b : Int) - a}"
