import Hpl.Front.Subset
open Hpl

abbrev G := ReaderT Bool (StateM UInt64)

def nextW : G UInt64 := modifyGet fun (s : UInt64) =>
  let s' := s * 6364136223846793005 + 1442695040888963407
  ((s' ^^^ (s' >>> 29)) * 0xBF58476D1CE4E5B9, s')
def below (n : Nat) : G Nat := do return ((← nextW) >>> 11).toNat % n
def pick [Inhabited α] (xs : List α) : G α := do return xs[(← below xs.length)]!

def isInt (t : Ty) : Bool := t != .bool && t != .f64 && t != .f32
def width : Ty → Nat | .u8 => 8 | .u16 => 16 | .u32 => 32 | .bool | .u64 | .usize | .f64 | .f32 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => 64

inductive HTy where
  | nat | pt | opt | list | arr | bytes | floats | pair | shape | map | str | q | arrq | arrf | arrp | pts
  | i8 | i16 | i32 | i64 | arrf32 | arri64 | v
  | int | arrint | optint | w
  | nn | sn | e | arrnn | arrsn | arre
  | ex | optn | opts | optq | optarr | u | exo | hs
  | so | arrso
  | node
  deriving BEq, Inhabited

def HTy.all : List HTy :=
  [.nat, .pt, .opt, .list, .arr, .bytes, .floats, .pair, .shape, .map, .str, .q, .arrq, .arrf, .arrp,
   .i8, .i16, .i32, .i64, .arrf32, .arri64, .v, .pts, .int, .arrint, .optint, .w, .nn, .sn, .e, .arrnn, .arrsn, .arre,
   .ex, .optn, .opts, .optq, .optarr, .u, .exo, .hs, .so, .arrso, .node]


inductive FTy where
  | sc (t : Ty)
  | h (t : HTy)
  deriving BEq, Inhabited

def tyName : FTy → String
  | .sc t => toString t.leanName
  | .h .node => "HNode"
  | .h .nat => "Nat" | .h .pt => "Pt" | .h .opt => "(Option UInt64)" | .h .list => "(List UInt64)"
  | .h .arr => "(Array UInt64)" | .h .bytes => "ByteArray" | .h .floats => "FloatArray"
  | .h .pair => "(UInt64 × Float)" | .h .shape => "Shape" | .h .map => "(Std.HashMap UInt64 UInt64)"
  | .h .str => "String"
  | .h .i8 => "Int8" | .h .i16 => "Int16" | .h .i32 => "Int32" | .h .i64 => "Int64"
  | .h .arrf32 => "(Array Float32)" | .h .arri64 => "(Array Int64)" | .h .v => "V"
  | .h .q => "Q" | .h .arrq => "(Array Q)" | .h .arrf => "(Array Float)" | .h .arrp => "(Array (UInt64 × Float))"
  | .h .pts => "(Array Pt)"
  | .h .nn => "(Nat × Nat)" | .h .sn => "(String × Nat)" | .h .e => "E"
  | .h .arrnn => "(Array (Nat × Nat))" | .h .arrsn => "(Array (String × Nat))" | .h .arre => "(Array E)"
  | .h .ex => "(Except String UInt64)" | .h .optn => "(Option Nat)" | .h .opts => "(Option String)" | .h .optq => "(Option Q)"
  | .h .optarr => "(Option (Array UInt64))" | .h .u => "U" | .h .exo => "(Except String (Option UInt64))" | .h .hs => "HS"
  | .h .so => "SO" | .h .arrso => "(Array SO)"
  | .h .int => "Int" | .h .arrint => "(Array Int)" | .h .optint => "(Option Int)" | .h .w => "W"

def prelude : String := "import Std.Data.HashMap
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
def E.show (e : E) : String := s!\"E {e.a} {e.s} {e.c}\"
structure SO where
  o : Option String
  k : Nat
deriving Inhabited
def SO.show (p : SO) : String := s!\"SO {p.o} {p.k}\"
inductive Shape where
  | circle (r : Float) | rect (w h : UInt32) (tag : Nat) | empty
def Pt.show (p : Pt) : String := s!\"Pt {p.a} {p.b.toBits} {p.c} {p.n}\"
def Q.show (q : Q) : String := s!\"Q {q.a} {q.b.toBits} {q.c} {q.d}\"
def V.show (v : V) : String := s!\"V {v.x.toBits} {v.n} {v.s} {v.w}\"
def W.show (w : W) : String := s!\"W {w.i} {w.k} {w.j}\"
def Shape.show : Shape → String
  | .circle r => s!\"circle {r.toBits}\" | .rect w h t => s!\"rect {w} {h} {t}\" | .empty => \"empty\"
@[extern \"hpl_live_blocks\"] opaque liveBlocks : IO Nat
-- loops with a Nat counter bounded by an array size or a computed Nat (Hpl/Pass/Narrow.lean)
@[noinline] partial def hSumF (a : FloatArray) (i : Nat) (acc : Float) : Float :=
  if i < a.size then hSumF a (i + 1) (acc + a[i]!) else acc
@[noinline] partial def hSumA (a : Array UInt64) (i : Nat) (acc : UInt64) : UInt64 :=
  if i < a.size then hSumA a (i + 1) (acc + a[i]! * (i * 3 + 1).toUInt64) else acc
@[noinline] partial def hSumB (a : ByteArray) (i : Nat) (acc : UInt8) : UInt8 :=
  if i + 1 < a.size then hSumB a (i + 1) (acc + a[i]! + a[i + 1]!) else acc
-- closures of known functions (hAdd3 a b is a partial application), application of function values, and
-- over-application (hIdN is applied to more arguments than it has parameters)
@[noinline] def hAdd3 (a b c : UInt64) : UInt64 := a * 3 + b + c
@[noinline] def hMix (a : UInt8) (n : Nat) (f : Float) : Float := f + a.toFloat + n.toFloat
@[noinline] def hApp (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline] def hAppF (f : Float → Float) (x : Float) : Float := f (f x)
def hIdN {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdN n f
-- copies of hIdN: hpl gives an `lcAny` parameter the one unboxed type every call passes, so a helper called at five types keeps
-- Lean's layout and hides; each copy is called with a closure and with one other type
def hIdM {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdM n f
def hIdK {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdK n f
def hIdJ {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdJ n f
def hIdX {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdX n f
-- a second polymorphic helper, and a consumer of a closed array (genExtras)
def hSel {α : Type} (b : Bool) (x y : α) : α := if b then x else y
@[noinline] def hCons (a : Array UInt64) (x : UInt64) : Array UInt64 := (a.push x).set! 0 x
-- a recursive function Lean does not specialise, called with a literal list of closures (Hpl.CallPat)
def hFirst : List (UInt64 → Option UInt64) → UInt64 → UInt64
  | [], x => x
  | f :: fs, x => match f x with
    | some y => y
    | none => hFirst fs x
-- rule F (Hpl.Fuse): the user's own guarded producers and a right consumer
def hfMap (f : UInt64 → UInt64) : List UInt64 → List UInt64
  | [] => []
  | x :: xs => f x :: hfMap f xs
def hfFilter (p : UInt64 → Bool) : List UInt64 → List UInt64
  | [] => []
  | x :: xs => if p x then x :: hfFilter p xs else hfFilter p xs
def hfSum : List UInt64 → UInt64
  | [] => 0
  | x :: xs => x * 3 + hfSum xs
def hfUpto (lo hi : Nat) : List UInt64 := if lo < hi then lo.toUInt64 :: hfUpto (lo + 1) hi else []
-- rule R: the user's backward counter, consing from the last element down
def hfDown (k : UInt64) (n : Nat) (acc : List UInt64) : List UInt64 :=
  if h : n = 0 then acc else hfDown k (n - 1) ((n - 1).toUInt64 * k :: acc)
termination_by n
decreasing_by omega
-- rule Z: the user's two-input right consumer
def hfDot : List UInt64 → List UInt64 → UInt64
  | x :: xs, y :: ys => x * y + hfDot xs ys
  | _, _ => 7
-- a closure in List.findSome? over List.range calls a mutually recursive continuation-passing function and allocates a closure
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
-- lambdas (lifted to `_lam_N`, compiled by hpl), a closure stored in a structure, a closure passed to Lean-compiled code
structure HFn where
  f : UInt64 → UInt64
  s : String
@[noinline] def hMkFn (a : UInt64) (s : String) : HFn := ⟨fun x => x * a + s.length.toUInt64, s⟩
@[noinline] def hRun (h : HFn) (x : UInt64) : UInt64 := h.f (h.f x) + h.s.utf8ByteSize.toUInt64
-- stored closures applied through a guard (Hpl.Closure): one of two lambdas by a test, one built by Lean's initializer, a list of them
@[noinline] def hMkFn2 (a : UInt64) (s : String) : HFn := if a % 2 == 0 then ⟨fun x => x + a, s⟩ else ⟨fun x => x ^^^ (a + s.length.toUInt64), s⟩
instance : Inhabited HFn := ⟨⟨id, \"\"⟩⟩
def hFnTab : Array HFn := #[⟨(· + 7), \"t\"⟩, ⟨fun x => x * 3 + 1, \"uu\"⟩]
@[noinline] def hRunAll (hs : List HFn) (x : UInt64) : UInt64 := hs.foldl (fun acc h => h.f acc + h.s.length.toUInt64) x
-- Int: a closure over an Int, a structure of Ints, calls into Lean's library
@[noinline] def hAppI (f : Int → Int) (x : Int) : Int := f (f x)
@[noinline] def hIntLib (a : Int) (n : UInt64) : Int :=
  Int.ofNat (toString a).length + Int.ofNat (hash a).toNat % 1000 + a ^ (n % 4).toNat + Int.ofNat a.toNat + (a >>> (n % 70).toNat)
-- stress shapes (stressOps): counters near 2^70, affine and out-of-range indices (panic, continue),
-- Range loops, pairs as loop state, arrays shared mid-loop, arrays of structs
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
-- a strided array read and written by one loop; `x` passes 2^63 after four iterations (small-words bits, Hpl/Pass/Narrow.lean `Entry.col`)
@[noinline] partial def hBump (a : Array (Nat × Nat)) (i x : Nat) : Array (Nat × Nat) :=
  if i < a.size then hBump (a.set! i (a[i]!.1 % 1000 + x, a[i]!.2 / 2)) (i + 1) (x * 65536 + 1) else a
-- sums by value (sumOps). The hv functions are compiled by hpl (`hvDecls`): results, `for` loop state with early return and
-- break, StateT/Except steps. The hl functions stay Lean's: sums passed to and returned from Lean code.
inductive U where
  | nil | txt (s : String) (n : Nat) | pt (q : Pt)
  deriving Inhabited
def U.key : U → UInt64
  | .nil => 0 | .txt _ n => n.toUInt64 | .pt q => q.a
def U.show : U → String
  | .nil => \"z\" | .txt s n => s!\"s {s} {n}\" | .pt q => s!\"p {q.show}\"
structure HS where
  o : Option UInt64
  e : Except String UInt64
  k : UInt64
  deriving Inhabited
def HS.show (h : HS) : String := s!\"HS {h.o} {h.e} {h.k}\"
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
  let mut acc := \"\"
  for p in a do
    if p.2 == n then throw s!\"hit {p.1}\"
    if acc.length > 12 then return acc
    acc := acc ++ p.1
  return acc
@[noinline] def hvClass (x : UInt64) (s : String) (q : Pt) : U :=
  match x % 3 with | 0 => .nil | 1 => .txt s x.toNat | _ => .pt q
@[noinline] def hvULoop (u0 : U) (n : UInt64) : U := Id.run do
  let mut u := u0
  for i in [0:(n % 6).toNat] do
    u := match u with
      | .nil => .txt \"\" i
      | .txt s k => if k > 3 then .pt ⟨k.toUInt64, 0.5, 1, k⟩ else .txt (s ++ \"a\") (k + i)
      | .pt q => if q.a % 2 == 0 then .nil else .pt { q with a := q.a + 1, n := q.n + i }
  return u
abbrev HM := StateT (Array UInt64) (Except String)
@[noinline] def hvStep (x : UInt64) : HM UInt64 := do
  let a ← get
  if x % 7 == 3 then throw s!\"bad {x}\"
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
  if q.a + x == 5 then throw \"five\"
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
@[noinline] def hlOptS (o : Option String) : Option String := o.map (· ++ \"L\")
-- tail recursion modulo cons (Hpl.Trmc, L4): a cons of the function's own result, a path that ends with another list
def hlBumpN : List Nat → List Nat
  | [] => []
  | x :: xs => (if x % 7 == 3 then x else x + 1) :: hlBumpN xs
def hlInsN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: hlInsN x ys
@[noinline] def hlHS (h : HS) (x : UInt64) : HS := { h with o := h.o.map (· + x), k := h.k ^^^ x }
-- a result of lent values that nothing reads. hpl inlines hjPick into hjSkip and both into their callers; where `e` is a
-- parameter the caller only reads, hjPick's results (fields of `e`, or a constant) meet in a join point whose HNode parameter is
-- borrowed and dead, and must not be released there.
@[noinline] def hjMk (x : UInt64) : HNode :=
  if x % 3 == 0 then .back (.seq (.ch x) (.ch 1)) else if x % 3 == 1 then .seq (.ch x) (.back (.ch (x + 1))) else .ch x
def hjSum : HNode → UInt64
  | .ch c => c | .back n => hjSum n * 3 + 1 | .seq a b => hjSum a * 5 + hjSum b
@[noinline] def hjLeaf : HNode := .ch 7
@[noinline] def hjPick (e : @& HNode) (n : Nat) : HNode × Nat :=
  match e with | .back f => (f, n + 1) | .seq _ g => (g, n + 2) | _ => (hjLeaf, n)
@[noinline] def hjSkip (e : @& HNode) (n : Nat) : Nat := (hjPick e n).2 * 2
"

def hvDecls : List String := ["hvFind", "hvBest", "hvFirstS", "hvClass", "hvULoop", "hvStep", "hvLoopM", "hvRunM", "hvStepQ", "hvLoopQ", "hvRunQ", "hlBumpN", "hlInsN", "hjMk", "hjSum", "hjPick", "hjSkip"]

structure Op where
  args : List FTy
  ret : FTy
  fmt : List String → String
  deriving Inhabited

def u64 : FTy := .sc .u64
def f64 : FTy := .sc .f64

def mkOp (args : List FTy) (r : FTy) (f : List String → String) : Op :=
  ⟨args, r, fun xs =>
    let b := f xs
    if (b.splitOn "match ").length > 1 && !b.endsWith s!" : {tyName r})" then s!"(({b}) : {tyName r})" else s!"({b})"⟩

def heapOps : List Op :=
  let op := mkOp
  let nat := FTy.h .nat; let pt := FTy.h .pt; let opt := FTy.h .opt; let list := FTy.h .list
  let arr := FTy.h .arr; let bytes := FTy.h .bytes; let floats := FTy.h .floats
  let pair := FTy.h .pair; let shape := FTy.h .shape; let map := FTy.h .map; let str := FTy.h .str
  let q := FTy.h .q; let arrq := FTy.h .arrq; let arrf := FTy.h .arrf; let arrp := FTy.h .arrp
  let a1 (f : String → String) : List String → String := fun | [a] => f a | _ => ""
  let a2 (f : String → String → String) : List String → String := fun | [a, b] => f a b | _ => ""
  let a3 (f : String → String → String → String) : List String → String :=
    fun | [a, b, c] => f a b c | _ => ""
  let idx (i : String) := s!"(({i}) % 8).toNat"
  ["+", "*", "/", "%", "-"].map (fun o => op [nat, nat] nat (a2 (s!"({·} {o} {·})"))) ++
  ["<", "<=", "=="].map (fun o => op [nat, nat] (.sc .bool) (a2 (s!"({·} {o} {·})"))) ++
  [op [u64] nat (a1 (s!"({·}).toNat")), op [nat] u64 (a1 (s!"({·}).toUInt64")),
   op [nat] nat (a1 (s!"({·} * 1180591620717411303424)")),
   op [u64, f64, .sc .u8, nat] pt (fun | [a, b, c, d] => s!"(⟨{a}, {b}, {c}, {d}⟩ : Pt)" | _ => ""),
   op [pt] u64 (a1 (s!"({·}).a")), op [pt] f64 (a1 (s!"({·}).b")),
   op [pt] (.sc .u8) (a1 (s!"({·}).c")), op [pt] nat (a1 (s!"({·}).n")),
   op [pt, u64] pt (a2 (s!"\{ {·} with a := {·} }")), op [pt, nat] pt (a2 (s!"\{ {·} with n := {·} }")),
   op [u64] opt (a1 (s!"(some {·} : Option UInt64)")), op [] opt (fun _ => "(none : Option UInt64)"),
   op [opt, u64] u64 (a2 (s!"({·}).getD {·}")), op [opt] (.sc .bool) (a1 (s!"({·}).isSome")),
   op [opt, u64] u64 (a2 fun o x => s!"((match {o} with | some v => v * (3 : UInt64) + {x} | none => {x}) : UInt64)"),
   op [opt, u64] opt (a2 (s!"(({·}).map (· + {·}))")),
   op [] list (fun _ => "([] : List UInt64)"), op [u64, list] list (a2 (s!"({·} :: {·})")),
   op [list] nat (a1 (s!"({·}).length")), op [list, u64] u64 (a2 (s!"({·}).headD {·}")),
   op [list] list (a1 (s!"({·}).reverse")), op [list] u64 (a1 (s!"(({·}).foldl (· + ·) 0)")),
   op [list, list] list (a2 (s!"({·} ++ {·})")),
   op [u64, u64] arr (a2 (s!"(#[{·}, {·}] : Array UInt64)")), op [] arr (fun _ => "(#[] : Array UInt64)"),
   op [arr, u64] arr (a2 (s!"({·}).push {·}")),
   op [arr, u64, u64] arr (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
   op [arr, u64] u64 (a2 fun a i => s!"({a})[{idx i}]!"), op [arr] nat (a1 (s!"({·}).size")),
   op [arr] u64 (a1 (s!"(({·}).foldl (· + ·) 0)")), op [arr, arr] arr (a2 (s!"({·} ++ {·})")),
   op [arr] arr (a1 (s!"({·}).pop")),
   op [floats, nat] f64 (a2 (s!"(hSumF {·} {·} 0.0)")), op [arr, nat] u64 (a2 (s!"(hSumA {·} {·} 0)")),
   op [bytes, nat] (.sc .u8) (a2 (s!"(hSumB {·} {·} 0)")), op [nat, nat] nat (a2 (s!"(hCnt {·} {·} 0)")),
   op [.sc .u8] bytes (a1 (s!"((ByteArray.emptyWithCapacity 4).push {·})")),
   op [bytes, .sc .u8] bytes (a2 (s!"({·}).push {·}")),
   op [bytes, u64] (.sc .u8) (a2 fun b i => s!"({b})[{idx i}]!"), op [bytes] nat (a1 (s!"({·}).size")),
   op [bytes, u64, .sc .u8] bytes (a3 fun b i x => s!"({b}).set! {idx i} {x}"),
   op [f64] floats (a1 (s!"((FloatArray.emptyWithCapacity 4).push {·})")),
   op [floats, f64] floats (a2 (s!"({·}).push {·}")),
   op [floats, u64] f64 (a2 fun b i => s!"({b})[{idx i}]!"), op [floats] nat (a1 (s!"({·}).size")),
   op [floats, u64, f64] floats (a3 fun b i x => s!"({b}).set! {idx i} {x}"),
   op [u64, f64] pair (a2 (s!"(({·}, {·}) : UInt64 × Float)")),
   op [pair] u64 (a1 (s!"({·}).1")), op [pair] f64 (a1 (s!"({·}).2")),
   op [pair, u64] pair (a2 fun p x => s!"(({p}).1 + {x}, ({p}).2)"),
   op [f64] shape (a1 (s!"(Shape.circle {·})")), op [] shape (fun _ => "Shape.empty"),
   op [.sc .u32, .sc .u32, nat] shape (a3 (s!"(Shape.rect {·} {·} {·})")),
   op [shape, u64] u64 (a2 fun sh x =>
     s!"((match {sh} with | .circle r => r.toUInt64 + {x} | .rect w h t => (w + h).toUInt64 + t.toUInt64 | .empty => {x}) : UInt64)"),
   op [] map (fun _ => "({} : Std.HashMap UInt64 UInt64)"),
   op [map, u64, u64] map (a3 (s!"({·}).insert {·} {·}")), op [map, u64] u64 (a2 (s!"({·}).getD {·} 0")),
   op [map, u64] map (a2 (s!"({·}).erase {·}")), op [map] nat (a1 (s!"({·}).size")),
   op [map, u64] (.sc .bool) (a2 (s!"({·}).contains {·}")),
   op [u64, u64] u64 (a2 (s!"(hApp (hAdd3 {·} 1) {·})")), op [u64, u64, u64] u64 (a3 (s!"(hApp (hAdd3 {·} {·}) {·})")),
   op [.sc .u8, nat, f64] f64 (a3 (s!"(hAppF (hMix {·} {·}) {·})")),
   op [u64, u64, u64] u64 (a3 fun a b c => s!"((hIdN 1 hApp) (hAdd3 {a} 2) {b} + hIdN 2 (hAdd3 {c}) 4 {b})"),
   op [u64, u64, u64] u64 (a3 fun a b c => s!"(hApp (fun (lv : UInt64) => lv * {a} + {b}) {c})"),
   op [u64, u64, u64] u64 (a3 fun a b c => s!"(hFirst [fun (lv : UInt64) => if lv > {a} then some (lv + {b}) else none, fun (lv : UInt64) => if lv % 3 == 1 then some (lv * {a}) else none] {c})"),
   op [arr, u64, u64] u64 (a3 fun xs a b => s!"(match hGo {xs} (.seq (.ch {a}) (.seq (.back (.ch {a})) (.ch {b}))) 0 #[] (fun lj lc => some (lj, lc)) with | some (lj, lc) => lj.toUInt64 + lc.foldl (fun (la : UInt64) (lo : Option (Nat × Nat)) => match lo with | some (lx, ly) => la * 3 + Nat.toUInt64 (lx + ly) | none => la) 0 | none => 7)"),
   op [f64, .sc .u8, f64] f64 (a3 fun a b c => s!"(hAppF (fun (lv : Float) => lv * {a} + ({b}).toFloat) {c})"),
   op [u64, str, u64] u64 (a3 fun a b c => s!"(hRun (hMkFn {a} {b}) {c})"),
   op [u64, str, u64] u64 (a3 fun a b c => s!"(hRun (hMkFn2 {a} {b}) {c})"),
   op [u64, u64] u64 (a2 fun a b => s!"(hRun (hFnTab[({a}).toNat % 2]!) {b})"),
   op [u64, str, u64] u64 (a3 fun a b c => s!"(hRunAll [hMkFn {a} {b}, hMkFn2 {c} {b}, hFnTab[({c}).toNat % 2]!] {a})"),
   op [list, u64] list (a2 fun l k => s!"(({l}).mergeSort (fun (lv lw : UInt64) => let m : UInt64 := {k} + 1; lv % m ≤ lw % m))"),
   op [arr, u64] arr (a2 fun xs k => s!"(({xs}).map (fun (lv : UInt64) => lv ^^^ {k}))"),
   op [arr, u64] u64 (a2 fun xs k => s!"((({xs}).filter (fun (lv : UInt64) => lv % ({k} ||| 1) != 0)).map (· * {k})).foldl (· + ·) (0 : UInt64)"),
   op [arr, u64] nat (a2 fun xs k => s!"((({xs}).map (· + {k})).foldl (fun (lc : Nat) (lv : UInt64) => if lv % 2 == 0 then lc + 1 else lc) 0)"),
   op [arr, arr] u64 (a2 fun xs ys => s!"((Array.zipWith (· * ·) {xs} {ys}).foldl (· ^^^ ·) 7)"),
   op [arrf, f64] f64 (a2 fun xs k => s!"((({xs}).map (· * {k})).filter (· < 1000)).foldl (· + ·) 0"),
   op [nat, f64] f64 (a2 fun n k => s!"((List.range ({n} % 40)).foldl (fun (la : FloatArray) (lv : Nat) => la.push (lv.toFloat * {k})) (FloatArray.emptyWithCapacity 4)).foldl (· + ·) 0"),
   op [arr, arr] u64 (a2 fun xs ys => s!"((({xs}).map (fun (lv : UInt64) => ({ys})[lv.toNat % (({ys}).size + 1)]!)).foldl (· + ·) 0)"),
   op [list, u64] list (a2 fun l k => s!"((({l}).filter (fun (lv : UInt64) => lv % ({k} ||| 1) != 0)).map (· * {k}))"),
   op [list, u64] u64 (a2 fun l k => s!"((({l}).map (· + {k})).filter (fun (lv : UInt64) => lv % 3 != 1)).foldl (· ^^^ ·) (5 : UInt64)"),
   op [list, u64] list (a2 fun l k => s!"(({l}).flatMap fun (lv : UInt64) => ((List.range (lv % 5).toNat).filter (· % 2 == 0)).map (fun (lw : Nat) => lw.toUInt64 + {k}))"),
   op [arr, u64] u64 (a2 fun xs k => s!"((({xs}).filter (fun (lv : UInt64) => lv % ({k} ||| 1) != 0)).toList.foldl (· + ·) (0 : UInt64))"),
   op [list, arr] u64 (a2 fun l ys => s!"((({l}).map (fun (lv : UInt64) => ({ys})[lv.toNat % (({ys}).size + 1)]!)).foldl (· + ·) (0 : UInt64))"),
   op [list, u64] u64 (a2 fun l k => s!"(hfSum (hfFilter (fun (lv : UInt64) => lv % 3 != 1) (hfMap (· + {k}) {l})))"),
   op [nat, u64] u64 (a2 fun n k => s!"((hfUpto 0 ({n} % 30)).foldl (fun (lc lv : UInt64) => lc * (3 : UInt64) + lv + ({k} : UInt64)) (1 : UInt64))"),
   op [list, arr] u64 (a2 fun l ys => s!"(hfSum (hfMap (fun (lv : UInt64) => ({ys})[lv.toNat % (({ys}).size + 1)]!) {l}))"),
   op [list, u64] u64 (a2 fun l k => s!"((({l}).map (· * {k})).sum + ((({l}).map (· + {k})).max?.getD 4))"),
   op [nat, u64] u64 (a2 fun n k => s!"((hfDown {k} ({n} % 30) []).foldl (fun (lc lv : UInt64) => lc * (3 : UInt64) + lv) (1 : UInt64))"),
   op [nat, u64] u64 (a2 fun n k => s!"((List.range ({n} % 30)).foldl (fun (lc : UInt64) (lw : Nat) => lc * (5 : UInt64) + lw.toUInt64 + ({k} : UInt64)) (2 : UInt64))"),
   op [nat, u64] u64 (a2 fun n k => s!"((List.replicate ({n} % 20) {k}).foldl (fun (lc lv : UInt64) => lc * (3 : UInt64) + lv) (1 : UInt64))"),
   op [list, u64] u64 (a2 fun l k => s!"(((({l}).map (· + {k})).zip (({l}).map (· * (3 : UInt64)))).foldl (fun (lc : UInt64) (lp : UInt64 × UInt64) => lc * (3 : UInt64) + lp.1 * lp.2) (1 : UInt64))"),
   op [list, u64] u64 (a2 fun l k => s!"((List.zipWith (fun (la lb : UInt64) => la * (5 : UInt64) + lb) ({l}) (hfMap (· + {k}) {l})).foldl (· + ·) (0 : UInt64))"),
   op [list, u64] u64 (a2 fun l k => s!"((({l}).zip (List.range ({l}).length)).foldl (fun (lc : UInt64) (lp : UInt64 × Nat) => lc + lp.1 * lp.2.toUInt64 + ({k} : UInt64)) (0 : UInt64))"),
   op [list, nat] u64 (a2 fun l n => s!"(hfDot {l} (hfUpto ({n} % 5) ({n} % 5 + 3)))"),
   op [list, arr] u64 (a2 fun l ys => s!"(((({l}).take 2).zip (({l}).map (fun (lv : UInt64) => ({ys})[lv.toNat % (({ys}).size + 1)]!))).foldl (fun (lc : UInt64) (lp : UInt64 × UInt64) => lc + lp.1 * lp.2) (0 : UInt64))"),
   op [list, u64] u64 (a2 fun l k => s!"(let lxs := ({l}).map (·.toNat % 100); let lys := hlInsN (({k}).toNat % 120) (hlBumpN lxs); (lys.length * 3 + lys.foldl (· * 5 + ·) 0 + lxs.foldl (· + ·) 0).toUInt64)"),
   op [list, u64] u64 (a2 fun l k => s!"(let lys := ({l}).map (fun (lv : UInt64) => lv.toNat % 1000 + ({k}).toNat % 7); (lys.length + lys.foldl (· + ·) 0).toUInt64)"),
   op [list, u64] u64 (a2 fun l k => s!"(let lys := ({l}).flatMap (fun (lv : UInt64) => ((List.range (lv % 5).toNat).filter (· % 2 == 0)).map (· + ({k}).toNat % 9)); (lys.length * 3 + lys.foldl (· + ·) 0).toUInt64)"),
   op [arr, u64] u64 (a2 fun xs k => s!"(let lys := ((({xs}).map (fun (lv : UInt64) => lv.toNat % 100)).filter (· % (({k}).toNat % 4 + 2) != 1)).toList; (lys.length + lys.foldl (· + ·) 0).toUInt64)"),
   op [list, arr] u64 (a2 fun l ys => s!"(let lys := ({l}).map (fun (lv : UInt64) => (({ys})[lv.toNat % (({ys}).size + 1)]!).toNat % 50); (lys.length + lys.foldl (· + ·) 0).toUInt64)"),
   op [list, u64] u64 (a2 fun l k => s!"(if (({l}).map (· + {k})).all (fun (lv : UInt64) => lv % 7 != 3) then (1 : UInt64) else 0)"),
   op [list, u64] u64 (a2 fun l k => s!"(((({l}).map (· * {k})).find? (fun (lv : UInt64) => lv % 5 == 0)).getD 9)"),
   op [list, arr, u64] u64 (a3 fun l ys k => s!"(if (({l}).map (fun (lv : UInt64) => ({ys})[lv.toNat % (({ys}).size + 1)]!)).any (· == {k}) then (1 : UInt64) else 0)"),
   op [list, arr, u64] u64 (a3 fun l ys k => s!"((({l}).map (· + {k})).foldl (fun (lc lv : UInt64) => lc + ({ys})[lv.toNat % (({ys}).size + 1)]!) (0 : UInt64))"),
   op [] str (fun _ => "\"\""), op [] str (fun _ => "\"abc\""), op [] str (fun _ => "\"héllo ∀ 😀\""),
   op [] str (fun _ => "\"q\\\"\\\\\\n??/\""),
   op [u64] str (a1 (s!"(toString {·})")), op [nat] str (a1 (s!"(toString {·})")),
   op [str, str] str (a2 (s!"({·} ++ {·})")), op [str] str (a1 (s!"({·}).push 'é'")),
   op [str] nat (a1 (s!"({·}).length")), op [str] u64 (a1 (s!"(({·}).utf8ByteSize.toUInt64)")),
   op [str, str] (.sc .bool) (a2 (s!"({·} == {·})")),
   op [u64, f64, .sc .u8, .sc .bool] q (fun | [a, b, c, d] => s!"(⟨{a}, {b}, {c}, {d}⟩ : Q)" | _ => ""),
   op [q] u64 (a1 (s!"({·}).a")), op [q] f64 (a1 (s!"({·}).b")), op [q] (.sc .u8) (a1 (s!"({·}).c")),
   op [q] (.sc .bool) (a1 (s!"({·}).d")), op [q, u64] q (a2 (s!"\{ {·} with a := {·} }")),
   op [q, q] arrq (a2 (s!"(#[{·}, {·}] : Array Q)")), op [] arrq (fun _ => "(#[] : Array Q)"),
   op [arrq, q] arrq (a2 (s!"({·}).push {·}")),
   op [arrq, u64, q] arrq (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
   op [arrq, u64] q (a2 fun a i => s!"({a})[{idx i}]!"), op [arrq] nat (a1 (s!"({·}).size")),
   op [arrq] u64 (a1 (s!"(({·}).foldl (fun (s : UInt64) (q : Q) => s + q.a) 0)")), op [arrq, arrq] arrq (a2 (s!"({·} ++ {·})")),
   op [arrq] arrq (a1 (s!"({·}).pop")),
   op [arrq, u64, u64] arrq (a3 fun a i j => s!"({a}).swapIfInBounds {idx i} {idx j}"),
   op [u64, q] arrq (a2 fun n x => s!"(Array.replicate {idx n} {x})"),
   op [f64, f64] arrf (a2 (s!"(#[{·}, {·}] : Array Float)")), op [arrf, f64] arrf (a2 (s!"({·}).push {·}")),
   op [arrf, u64, f64] arrf (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
   op [arrf, u64] f64 (a2 fun a i => s!"({a})[{idx i}]!"), op [arrf] nat (a1 (s!"({·}).size")),
   op [arrf] f64 (a1 (s!"(({·}).foldl (· + ·) 0)")), op [arrf] arrf (a1 (s!"({·}).pop")),
   op [pair, pair] arrp (a2 (s!"(#[{·}, {·}] : Array (UInt64 × Float))")),
   op [arrp, pair] arrp (a2 (s!"({·}).push {·}")),
   op [arrp, u64, pair] arrp (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
   op [arrp, u64] pair (a2 fun a i => s!"({a})[{idx i}]!"), op [arrp] nat (a1 (s!"({·}).size")),
   op [arrp] u64 (a1 (s!"(({·}).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0)"))] ++
  let f32 := FTy.sc .f32; let i64 := FTy.h .i64; let i32 := FTy.h .i32; let i8 := FTy.h .i8
  let arrf32 := FTy.h .arrf32; let arri64 := FTy.h .arri64; let v := FTy.h .v
  [op [f32, f32] arrf32 (a2 (s!"(#[{·}, {·}] : Array Float32)")), op [arrf32, f32] arrf32 (a2 (s!"({·}).push {·}")),
   op [arrf32, u64, f32] arrf32 (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
   op [arrf32, u64] f32 (a2 fun a i => s!"({a})[{idx i}]!"), op [arrf32] nat (a1 (s!"({·}).size")),
   op [arrf32] f32 (a1 (s!"(({·}).foldl (· + ·) 0)")), op [arrf32] arrf32 (a1 (s!"({·}).pop")),
   op [arrf32, arrf32] arrf32 (a2 (s!"({·} ++ {·})")), op [u64, f32] arrf32 (a2 fun n x => s!"(Array.replicate {idx n} {x})"),
   op [i64, i64] arri64 (a2 (s!"(#[{·}, {·}] : Array Int64)")), op [arri64, i64] arri64 (a2 (s!"({·}).push {·}")),
   op [arri64, u64, i64] arri64 (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
   op [arri64, u64] i64 (a2 fun a i => s!"({a})[{idx i}]!"), op [arri64] nat (a1 (s!"({·}).size")),
   op [arri64] i64 (a1 (s!"(({·}).foldl (· + ·) 0)")), op [arri64, arri64] arri64 (a2 (s!"({·} ++ {·})")),
   op [f32, i32, i8, .sc .u16] v (fun | [a, b, c, d] => s!"(⟨{a}, {b}, {c}, {d}⟩ : V)" | _ => ""),
   op [v] f32 (a1 (s!"({·}).x")), op [v] i32 (a1 (s!"({·}).n")), op [v] i8 (a1 (s!"({·}).s")),
   op [v] (.sc .u16) (a1 (s!"({·}).w")), op [v, f32] v (a2 (s!"\{ {·} with x := {·} }")),
   op [arrf32, v] arrf32 (a2 (s!"({·}).push ({·}).x"))]

def strideOps : List Op :=
  let op := mkOp
  let nat := FTy.h .nat; let u64 := FTy.sc .u64; let str := FTy.h .str
  let a1 (f : String → String) : List String → String := fun | [a] => f a | _ => ""
  let a2 (f : String → String → String) : List String → String := fun | [a, b] => f a b | _ => ""
  let a3 (f : String → String → String → String) : List String → String :=
    fun | [a, b, c] => f a b c | _ => ""
  let idx (i : String) := s!"(({i}) % 8).toNat"
  let so := FTy.h .so; let arrso := FTy.h .arrso
  let per (el ar : FTy) (tn : String) (len : String) (modf : String) : List Op :=
    [op [el, el] ar (a2 (s!"(#[{·}, {·}] : Array {tn})")), op [] ar (fun _ => s!"(#[] : Array {tn})"),
     op [ar, el] ar (a2 (s!"({·}).push {·}")),
     op [ar, u64, el] ar (a3 fun a i x => s!"({a}).set! {idx i} {x}"),
     op [ar, u64] el (a2 fun a i => s!"({a})[{idx i}]!"), op [ar] nat (a1 (s!"({·}).size")),
     op [ar] nat (a1 fun a => s!"(({a}).foldl (fun (s : Nat) (p : {tn}) => s + {len}) 0)"),
     op [ar] nat (a1 fun a => s!"(Id.run (forIn {a} (0 : Nat) fun (p : {tn}) (s : Nat) => pure (ForInStep.yield (s * 3 + {len}))))"),
     op [ar, ar] ar (a2 fun a b => s!"(let ab := {a}; let bb := {b}; if ab.size + bb.size ≤ 16 then ab ++ bb else ab)"),
     op [ar] ar (a1 (s!"({·}).pop")), op [ar] ar (a1 (s!"({·}).reverse")),
     op [ar] el (a1 (s!"({·}).back!")),
     op [ar, u64, u64] ar (a3 fun a i j => s!"({a}).swapIfInBounds {idx i} {idx j}"),
     op [ar, u64] ar (a2 fun a i => s!"({a}).modify {idx i} {modf}"),
     op [u64, el] ar (a2 fun n x => s!"(Array.replicate {idx n} {x})"),
     op [ar, el] ar (a2 fun a x => s!"(let sh := {a}; if sh.size ≤ 8 then (sh.push {x}) ++ sh else sh.pop)"),
     op [ar, u64, el] ar (a3 fun a i x => s!"(let sh := {a}; if sh.size ≤ 8 then (sh.set! {idx i} {x}).pop ++ sh else sh.pop)"),
     op [ar, u64, u64] ar (a3 fun a i j => s!"(let sh := {a}; if sh.size ≤ 8 then (sh.swapIfInBounds {idx i} {idx j}) ++ sh.pop else sh.pop)")]
  per (.h .nn) (.h .arrnn) "(Nat × Nat)" "p.1 + p.2" "(fun p => (p.2, p.1 + 1))" ++
  per (.h .sn) (.h .arrsn) "(String × Nat)" "p.1.length + p.2" "(fun p => (p.1 ++ \"x\", p.2 * 3))" ++
  per (.h .e) (.h .arre) "E" "p.a + p.s.length + p.c" "(fun p => { p with a := p.c, s := p.s ++ \"y\" })" ++
  [op [nat, nat] (.h .nn) (a2 (s!"(({·}, {·}) : Nat × Nat)")), op [.h .nn] nat (a1 (s!"({·}).1")),
   op [.h .nn] nat (a1 (s!"({·}).2")),
   op [str, nat] (.h .sn) (a2 (s!"(({·}, {·}) : String × Nat)")), op [.h .sn] str (a1 (s!"({·}).1")),
   op [.h .sn] nat (a1 (s!"({·}).2")),
   op [nat, str, nat] (.h .e) (a3 (s!"(⟨{·}, {·}, {·}⟩ : E)")), op [.h .e] nat (a1 (s!"({·}).a")),
   op [.h .e] str (a1 (s!"({·}).s")), op [.h .e] nat (a1 (s!"({·}).c")),
   op [.h .e, nat] (.h .e) (a2 (s!"\{ {·} with c := {·} }")),
   op [str, nat] so (a2 fun s n => s!"(let son := {n}; (⟨if son % 2 == 0 then some ({s} ++ \"s\") else none, son⟩ : SO))"),
   op [so] nat (a1 (s!"(match ({·}).o with | some t => t.length + 1 | none => 0)")), op [so] nat (a1 (s!"({·}).k")),
   op [so, nat] so (a2 (s!"\{ {·} with k := {·} }")), op [so, str] so (a2 (s!"\{ {·} with o := some ({·} ++ \"o\") }")),
   op [so] nat (a1 fun p => s!"(let p := {p}; (match p.o with | some t => t.length | none => p.k) + p.k)"),
   op [so, so] arrso (a2 (s!"(#[{·}, {·}] : Array SO)")),
   op [arrso, so] arrso (a2 fun a x => s!"(let sox := {x}; (({a}).push sox).push sox)"),
   op [arrso, u64] so (a2 fun a i => s!"({a})[{idx i}]!"), op [arrso] nat (a1 (s!"({·}).size")),
   op [.h .arrnn] nat (a1 fun a => s!"(({a}).foldl (fun (s : Nat) (p : Nat × Nat) => (s + p.1 % 1000 + p.2 / 3) % 1000003) 0)"),
   op [.h .arrnn, nat] (.h .arrnn) (a2 (s!"(hBump {·} 0 ({·} % 5))")),
   op [.h .arrnn, nat] (.h .arrnn) (a2 fun a n => s!"(({a}).push ({n} + 9223372036854775808, {n} % 3))")]

def sumOps : List Op :=
  let op := mkOp
  let nat := FTy.h .nat; let u64 := FTy.sc .u64; let str := FTy.h .str; let bool := FTy.sc .bool
  let opt := FTy.h .opt; let arr := FTy.h .arr; let ex := FTy.h .ex; let exo := FTy.h .exo; let u := FTy.h .u; let hs := FTy.h .hs
  let a1 (f : String → String) : List String → String := fun | [a] => f a | _ => ""
  let a2 (f : String → String → String) : List String → String := fun | [a, b] => f a b | _ => ""
  let a3 (f : String → String → String → String) : List String → String :=
    fun | [a, b, c] => f a b c | _ => ""
  let per (el o : FTy) (tn len modf : String) : List Op :=
    let m (x d : String) := s!"((match {x} with | some p => {len} | none => {d}) : Nat)"
    [op [el] o (a1 (s!"(some {·} : Option {tn})")), op [] o (fun _ => s!"(none : Option {tn})"),
     op [o, el] el (a2 (s!"({·}).getD {·}")), op [o] bool (a1 (s!"({·}).isSome")),
     op [o] nat (a1 (m · "7")), op [o] o (a1 (s!"({·}).map {modf}")),
     op [o, o] o (a2 (s!"({·} <|> {·})")),
     op [bool, el] o (a2 fun c x => s!"(if {c} then some {x} else none : Option {tn})"),
     op [o, o, u64] o (a3 fun a b i => s!"(let sa := {a}; let sb := {b}; (#[sa, sb, sa])[({i} % 4).toNat]?.getD sb)"),
     op [o, o] nat (a2 fun a b => s!"(#[{a}, {b}].foldl (fun (s : Nat) (o : Option {tn}) => s * 3 + {m "o" "1"}) 0)"),
     op [o, nat] nat (a2 fun a n => s!"(let pr := hIdN 1 ({a}, {n}); {m "pr.1" "2"} + pr.2)"),
     op [o, u64] u64 (a2 fun a x => s!"(hApp (fun (lv : UInt64) => lv * (3 : UInt64) + Nat.toUInt64 {m a "5"}) {x})"),
     op [o] o (a1 fun a => s!"(let sh := {a}; match sh with | some p => (if ({len}) % 2 == 0 then sh else none) | none => sh)"),
     op [o, o] nat (a2 fun a b => s!"(let sh := {a}; {m "sh" "3"} + {m s!"(sh <|> {b})" "4"})")]
  per (.h .nat) (.h .optn) "Nat" "p" "(fun (p : Nat) => p + 1)" ++ per str (.h .opts) "String" "p.length" "(fun (p : String) => p ++ \"m\")" ++
  per (.h .q) (.h .optq) "Q" "p.a.toNat" "(fun (q : Q) => { q with a := q.a + 1 })" ++
  per arr (.h .optarr) "(Array UInt64)" "p.size" "(fun (p : Array UInt64) => p.push 1)" ++
  [
   op [arr, u64] opt (a2 fun a x => s!"(({a}).toList.find? (· > {x}))"), op [arr, u64] (.h .optn) (a2 fun a x => s!"(({a}).findIdx? (· == {x}))"),
   op [.h .map, u64] opt (a2 (s!"(({·}).get? {·})")), op [.h .arrq, u64] (.h .optq) (a2 fun a x => s!"(({a}).find? (fun (q : Q) => q.a > {x}))"),
   op [.h .arrq] (.h .optq) (a1 (s!"({·}).back?")), op [arr, u64] (.h .optn) (a2 fun a i => s!"((({a})[({i} % 8).toNat]?).map (fun (lv : UInt64) => lv.toNat))"),
   op [.h .arrsn, nat] (.h .opts) (a2 fun a n => s!"((({a}).find? (fun (p : String × Nat) => p.2 > {n})).map (fun (p : String × Nat) => p.1))"),
   op [.h .opts] (.h .opts) (a1 (s!"(hlOptS {·})")), op [ex, u64] ex (a2 (s!"(hlEx {·} {·})")), op [u] u (a1 (s!"(hlU {·})")),
   op [hs, u64] hs (a2 (s!"(hlHS {·} {·})")),
   op [.h .optarr, u64] arr (a2 fun o x => s!"(match {o} with | some a => a.push {x} | none => #[{x}])"),
   op [arr, u64] (.h .optarr) (a2 fun a i => s!"(let sa := {a}; if sa.size > ({i} % 4).toNat then some (sa.set! 0 {i}) else none)"),
   op [arr, u64] opt (a2 (s!"(hvFind {·} {·})")), op [arr, u64, .h .optn] (.h .optn) (a3 (s!"(hvBest {·} {·} {·})")),
   op [.h .arrsn, nat] str (a2 fun a n => s!"(match hvFirstS {a} {n} with | .ok s => s | .error e => e ++ \"!\")"),
   op [arr, u64, u64] u64 (a3 fun a n x => s!"(match hvRunM {a} {n} {x} with | .ok (s, a) => s + (a.push 1).size.toUInt64 | .error e => e.length.toUInt64)"),
   op [arr, u64, u64] arr (a3 fun a n x => s!"(match hvRunM {a} {n} {x} with | .ok (s, a) => a.push s | .error _ => #[])"),
   op [.h .q, u64, u64] opt (a3 fun q n x => s!"(match hvRunQ {q} {n} {x} with | .ok (r, q) => r.map (· + q.a) | .error _ => some 9)"),
   op [.h .q, u64, u64] (.h .q) (a3 fun q n x => s!"(match hvRunQ {q} {n} {x} with | .ok (_, q) => q | .error e => ⟨e.length.toUInt64, 0.5, 2, true⟩)"),
   op [u64] ex (a1 (s!"(Except.ok {·} : Except String UInt64)")), op [str] ex (a1 (s!"(Except.error {·} : Except String UInt64)")),
   op [u64, str] ex (a2 fun x s => s!"(if {x} % 3 == 0 then Except.error {s} else Except.ok ({x} * 2) : Except String UInt64)"),
   op [ex, u64] u64 (a2 fun e x => s!"(match {e} with | .ok v => v + {x} | .error s => s.length.toUInt64)"),
   op [ex] str (a1 fun e => s!"(match {e} with | .ok v => toString v | .error s => s)"),
   op [ex, u64] ex (a2 fun e x => s!"(do let v ← {e}; if v % 2 == 0 then throw \"even\" else pure (v + {x}) : Except String UInt64)"),
   op [ex] opt (a1 (s!"({·}).toOption")),
   op [ex, u64] u64 (a2 fun e x => s!"(hApp (fun (lv : UInt64) => match {e} with | .ok v => v + lv | .error s => s.length.toUInt64 * lv) {x})"),
   op [ex, u64] u64 (a2 fun e x => s!"(let sh := {e}; (match hlEx sh {x} with | .ok v => v | .error s => s.length.toUInt64) + (match sh with | .ok v => v * 3 | .error _ => 1))"),
   op [ex, ex, u64] ex (a3 fun a b i => s!"(let sa := {a}; (#[sa, {b}, sa])[({i} % 4).toNat]?.getD sa)"),
   op [] u (fun _ => "U.nil"), op [str, nat] u (a2 (s!"(U.txt {·} {·})")), op [.h .pt] u (a1 (s!"(U.pt {·})")),
   op [u64, str, .h .pt] u (a3 (s!"(hvClass {·} {·} {·})")), op [u, u64] u (a2 (s!"(hvULoop {·} {·})")),
   op [u, u64] u64 (a2 fun v x => s!"(match {v} with | .nil => {x} | .txt s n => s.length.toUInt64 + n.toUInt64 | .pt q => q.a + q.n.toUInt64)"),
   op [u] u (a1 fun v => s!"(match {v} with | .txt s n => U.txt (s ++ \"!\") (n + 1) | .pt q => U.pt \{ q with a := q.a + 1 } | x => x)"),
   op [u] (.h .opts) (a1 fun v => s!"(match {v} with | .txt s _ => some s | _ => none)"), op [u] str (a1 (s!"({·}).show")),
   op [u] (.h .pt) (a1 fun v => s!"(match {v} with | .pt q => q | .txt _ n => ⟨1, 0.5, 2, n⟩ | .nil => ⟨0, 0.0, 0, 0⟩)"),
   op [u, u64] u64 (a2 fun v x => s!"(hApp (fun (lv : UInt64) => match {v} with | .nil => lv | .txt s _ => lv + s.length.toUInt64 | .pt q => lv ^^^ q.a) {x})"),
   op [u, u, u64] u (a3 fun a b i => s!"(let sa := {a}; (#[sa, {b}, sa])[({i} % 4).toNat]?.getD sa)"),
   op [u] nat (a1 fun v => s!"(let sh := {v}; (hlU sh).show.length + (match sh with | .txt _ n => n | _ => 2))"),
   op [opt] exo (a1 (s!"(Except.ok {·} : Except String (Option UInt64))")), op [str] exo (a1 (s!"(Except.error {·} : Except String (Option UInt64))")),
   op [ex] exo (a1 fun e => s!"(match {e} with | .ok v => .ok (if v % 2 == 0 then some v else none) | .error s => .error s : Except String (Option UInt64))"),
   op [exo, u64] u64 (a2 fun e x => s!"(match {e} with | .ok (some v) => v + {x} | .ok none => {x} | .error s => s.length.toUInt64)"),
   op [exo] opt (a1 fun e => s!"(match {e} with | .ok o => o | .error _ => some 3)"),
   op [exo] ex (a1 fun e => s!"(match {e} with | .ok (some v) => .ok v | .ok none => .error \"none\" | .error s => .error (s ++ \"?\") : Except String UInt64)"),
   op [exo, exo] exo (a2 fun a b => s!"(let sh := {a}; match sh with | .ok none => {b} | _ => sh)"),
   op [opt, ex, u64] hs (a3 (s!"(⟨{·}, {·}, {·}⟩ : HS)")), op [hs] opt (a1 (s!"({·}).o")), op [hs] ex (a1 (s!"({·}).e")),
   op [hs, ex] hs (a2 (s!"\{ {·} with e := {·} }")), op [hs, u64] hs (a2 fun h x => s!"\{ {h} with o := some ({h}.k + {x}) }"),
   op [hs] u64 (a1 fun h => s!"(let sh := {h}; sh.o.getD sh.k + (match sh.e with | .ok v => v | .error s => s.length.toUInt64))"),
   op [u64] (.h .node) (a1 (s!"(hjMk {·})")), op [.h .node] u64 (a1 (s!"(hjSum {·})")),
   op [.h .node] (.h .node) (a1 (s!"(HNode.back {·})")), op [.h .node, .h .node] (.h .node) (a2 (s!"(HNode.seq {·} {·})")),
   op [.h .node, nat] nat (a2 (s!"(hjSkip {·} {·})")), op [.h .node, nat] (.h .node) (a2 (s!"(hjPick {·} {·}).1")),
   op [.h .node, nat] nat (a2 (s!"(hjPick {·} {·}).2"))]

def signedOps : List Op :=
  let sg : List (HTy × Ty × String) := [(.i8, .u8, "8"), (.i16, .u16, "16"), (.i32, .u32, "32"), (.i64, .u64, "64")]
  let nm (w : String) := s!"Int{w}"
  sg.flatMap fun (h, u, w) =>
    let t := FTy.h h
    (["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"].map fun o =>
      (⟨[t, t], t, fun | [a, b] => s!"({a} {o} {b})" | _ => ""⟩ : Op)) ++
    (["<", "<=", "==", "!="].map fun o =>
      (⟨[t, t], .sc .bool, fun | [a, b] => s!"({a} {o} {b})" | _ => ""⟩ : Op)) ++
    [⟨[t], t, fun | [a] => s!"(-{a})" | _ => ""⟩, ⟨[t], t, fun | [a] => s!"({a}).abs" | _ => ""⟩,
     ⟨[t], .sc u, fun | [a] => s!"({a}).to{tyName (.sc u)}" | _ => ""⟩,
     ⟨[.sc u], t, fun | [a] => s!"({a}).to{nm w}" | _ => ""⟩,
     ⟨[t], .sc .f64, fun | [a] => s!"({a}).toFloat" | _ => ""⟩, ⟨[t], .sc .f32, fun | [a] => s!"({a}).toFloat32" | _ => ""⟩,
     ⟨[.sc .f64], t, fun | [a] => s!"({a}).to{nm w}" | _ => ""⟩, ⟨[.sc .f32], t, fun | [a] => s!"({a}).to{nm w}" | _ => ""⟩] ++
    (sg.filter (·.1 != h)).map fun (h2, _, w2) =>
      (⟨[t], .h h2, fun | [a] => s!"({a}).to{nm w2}" | _ => ""⟩ : Op)

def intOps : List Op :=
  let op := mkOp
  let i := FTy.h .int; let ai := FTy.h .arrint; let oi := FTy.h .optint; let w := FTy.h .w; let nat := FTy.h .nat
  let a1 (f : String → String) : List String → String := fun | [a] => f a | _ => ""
  let a2 (f : String → String → String) : List String → String := fun | [a, b] => f a b | _ => ""
  let a3 (f : String → String → String → String) : List String → String := fun | [a, b, c] => f a b c | _ => ""
  let bin (o : String) := op [i, i] i (a2 (s!"{·} {o} {·}"))
  let bc (o : String) := op [i, i] (.sc .bool) (a2 (s!"{·} {o} {·}"))
  let fn (f : String) := op [i, i] i (a2 (s!"Int.{f} {·} {·}"))
  ["+", "-", "*", "/", "%"].map bin ++ ["tdiv", "tmod", "fdiv", "fmod", "ediv", "emod"].map fn ++ ["min", "max"].map (fun f => op [i, i] i (a2 (s!"{f} {·} {·}"))) ++
  ["<", "<=", "==", "!="].map bc ++
  [op [i] i (a1 (s!"-{·}")), op [i] nat (a1 (s!"{·}.natAbs")), op [i] nat (a1 (s!"{·}.toNat")),
   op [nat] i (a1 (s!"Int.ofNat {·}")), op [nat] i (a1 (s!"Int.negSucc {·}")), op [.sc .u64] i (a1 (s!"Int.ofNat ({·}).toNat")),
   op [i] i (a1 (s!"{·}.sign")),
   op [i, .sc .u64] i (a2 (s!"(hIntLib {·} {·})")), op [i] nat (a1 (s!"(toString {·}).length")),
   op [i, i, i] i (a3 fun a b c => s!"(hAppI (fun (lv : Int) => lv * {a} + {b}) {c})"),
   op [i, i] i (a2 (s!"(hAppI (· + {·}) {·})")),
   op [i, i] ai (a2 (s!"(#[{·}, {·}] : Array Int)")), op [ai, i] ai (a2 (s!"({·}).push {·}")),
   op [ai, .sc .u64, i] ai (a3 fun a k x => s!"({a}).set! ({k} % 5).toNat {x}"),
   op [ai, .sc .u64] i (a2 fun a k => s!"({a})[({k} % 5).toNat]!"), op [ai] nat (a1 (s!"({·}).size")),
   op [ai] i (a1 (s!"(({·}).foldl (· + ·) 0)")), op [ai] i (a1 (s!"(({·}).foldl (· * ·) 1)")), op [ai, ai] ai (a2 (s!"({·} ++ {·})")),
   op [i] oi (a1 (s!"(some {·} : Option Int)")), op [] oi (fun _ => "(none : Option Int)"),
   op [oi, i] i (a2 (s!"({·}).getD {·}")),
   op [i, .sc .u64, i] w (a3 fun a k b => s!"(⟨{a}, {k}, {b}⟩ : W)"), op [w] i (a1 (s!"({·}).i")), op [w] i (a1 (s!"({·}).j")),
   op [w, i] w (a2 (s!"\{ {·} with i := {·} }")), op [w, i] w (a2 fun x y => s!"\{ {x} with j := {x}.j * {y} + {x}.i }")] ++
  ["8", "16", "32", "64"].flatMap fun n =>
    [op [i] (.h (if n == "8" then .i8 else if n == "16" then .i16 else if n == "32" then .i32 else .i64)) (a1 (s!"Int{n}.ofInt {·}")),
     op [.h (if n == "8" then .i8 else if n == "16" then .i16 else if n == "32" then .i32 else .i64)] i (a1 (s!"({·}).toInt"))]

def stressOps : List Op :=
  let op := mkOp
  let nat := FTy.h .nat; let arr := FTy.h .arr; let bytes := FTy.h .bytes; let pair := FTy.h .pair
  let pt := FTy.h .pt; let pts := FTy.h .pts
  let a2 (f : String → String → String) : List String → String := fun | [a, b] => f a b | _ => ""
  let a3 (f : String → String → String → String) : List String → String :=
    fun | [a, b, c] => f a b c | _ => ""
  let a4 (f : String → String → String → String → String) : List String → String :=
    fun | [a, b, c, d] => f a b c d | _ => ""
  [op [nat, nat] u64 (a2 (s!"(hNear {·} {·})")), op [arr, nat] u64 (a2 (s!"(sAff {·} {·} 0 0)")),
   op [arr] u64 (fun | [a] => s!"(sSize {a} 0 0)" | _ => ""),
   op [arr, nat, nat, nat] u64 (a4 (s!"(hRange {·} {·} {·} {·})")), op [bytes, nat] (.sc .u8) (a2 (s!"(hRangeB {·} {·})")),
   op [arr, nat, arr] u64 (a3 (s!"(sShare {·} 0 {·} {·})")), op [arr, nat, pair] pair (a3 (s!"(sPair {·} 0 {·} {·})")),
   op [nat, nat] nat (a2 (s!"(sPN 0 {·} ({·}, 1))")),
   op [] pts (fun _ => "(#[] : Array Pt)"), op [pts, pt] pts (a2 (s!"({·}).push {·}")),
   op [pts, nat] pt (a2 (s!"({·})[{·} % 5]!")), op [pts] u64 (fun | [a] => s!"(sPts {a} 0 0)" | _ => ""),
   op [pts, u64] pts (a2 (s!"(sPtsSet {·} 0 {·})")), op [pts] nat (fun | [a] => s!"({a}).size" | _ => "")]

def mapMOps : List Op :=
  let tys : List (FTy × String × String × String) := [
    (.sc .u64, "UInt64", "x", "x"), (.sc .f64, "Float", "Float.ofBits x", "x.toBits"), (.h .nat, "Nat", "x.toNat", "x.toUInt64"),
    (.h .str, "String", "toString x", "x.length.toUInt64"), (.h .q, "Q", "⟨x, 1.5, x.toUInt8, x % 2 == 0⟩", "x.a"),
    (.h .v, "V", "⟨Float32.ofBits x.toUInt32, Int32.ofInt (Int.ofNat x.toNat), Int8.ofInt (Int.ofNat x.toNat), x.toUInt16⟩", "x.w.toUInt64"),
    (.h .u, "U", "(match x % 3 with | 0 => U.nil | 1 => U.txt (toString x) x.toNat | _ => U.pt ⟨x, 0.5, 1, x.toNat⟩)",
     "U.key x")]
  tys.zipIdx.flatMap fun ((a, an, _, ka), i) =>
    [1, 3].flatMap fun d =>
      let (_, bn, ib, kb) := tys[(i + d) % tys.length]!
      let arr := fun (xs : List String) => s!"((#[{xs[0]!}, {xs[1]!}, {xs[0]!}] : Array {an}).extract 0 ({xs[2]!} % 4).toNat)"
      let cond := fun (k : String) => s!"(let x := e; {ka}) % 5 == {k} % 5"
      let val := s!"(let x := (let x := e; {ka}) + 1; {ib})"
      let fin := s!"((match r with | .ok ys => ys.foldl (fun (s : UInt64) (y : {bn}) => s * 3 + (let x := y; {kb})) 0 | .error m => m.length.toUInt64) : UInt64)"
      [⟨[a, a, .sc .u64, .sc .u64], .sc .u64, fun
          | [x, y, n, k] => s!"(let r := ({arr [x, y, n]}).mapM (fun (e : {an}) => if {cond k} then (Except.error \"e\" : Except String {bn}) else Except.ok {val}); {fin})"
          | _ => ""⟩,
       ⟨[a, a, .sc .u64, .sc .u64], .sc .u64, fun
          | [x, y, n, k] => s!"(let r := (({arr [x, y, n]}).mapM (fun (e : {an}) => (do modify (· + 1); if {cond k} then throw \"e\" else pure {val} : StateT UInt64 (Except String) {bn}))).run {k}; let r := r.map (fun (p : Array {bn} × UInt64) => p.1); {fin})"
          | _ => ""⟩]

def effOps : List Op :=
  let nat := FTy.h .nat; let arr := FTy.h .arr; let list := FTy.h .list; let opt := FTy.h .opt
  let a2 (f : String → String → String) : List String → String := fun | [a, b] => f a b | _ => ""
  let a3 (f : String → String → String → String) : List String → String := fun | [a, b, c] => f a b c | _ => ""
  let pan (k : String) (v : String) : String := s!"(if {v} % 4 == ({k}) % 4 then panic! s!\"pe \{{v}}\" else {v})"
  let pan2 (k : String) (v : String) : String := s!"(if {v} % 3 == ({k}) % 3 then panic! s!\"pf \{{v}}\" else {v} + 1)"
  let eff (i : Nat) (k v : String) : String := if i % 2 == 0 then pan k v else pan2 k v
  let cnt := "foldl (fun (c : UInt64) _ => c + 1) 0"
  (List.range 2).flatMap fun i => [
   mkOp [nat, nat, u64] u64 (a3 fun n m k => s!"(Nat.bitwise (fun (ba bb : Bool) => if (ba && !bb) && ({eff i k "(1 : UInt64)"}) == 0 then panic! s!\"pb \{{n}}\" else ba || bb) {n} {m}).toUInt64"),
   mkOp [arr, nat, u64] u64 (a3 fun xs n k => s!"((({xs}).map (fun (lv : UInt64) => Nat.bitwise (fun ba bb => if ba && !bb && lv % 3 == ({k}) % 3 then panic! s!\"pb \{lv}\" else ba || bb) lv.toNat ({n} % 9))).{cnt})"),
   mkOp [nat, u64] u64 (a2 fun n k => s!"(Nat.fold ({n} % 6) (fun (li : Nat) (_ : li < ({n} % 6)) (c : UInt64) => c + (let lv := li.toUInt64; {eff i k "lv"})) 0)"),
   mkOp [nat, u64] u64 (a2 fun n k => s!"(Nat.fold ({n} % 6) (fun (li : Nat) (_ : li < ({n} % 6)) (c : UInt64) => let _ := {eff i k "li.toUInt64"}; c + 1) 0)"),
   mkOp [nat, u64] u64 (a2 fun n k => s!"(if Nat.all ({n} % 6) (fun (li : Nat) (_ : li < ({n} % 6)) => ({eff i k "li.toUInt64"}) != 7) then (1 : UInt64) else 0)"),
   mkOp [nat, u64] u64 (a2 fun n k => s!"(if Nat.any ({n} % 6) (fun (li : Nat) (_ : li < ({n} % 6)) => ({eff i k "li.toUInt64"}) == 7) then (1 : UInt64) else 0)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"((({xs}).map (fun (lv : UInt64) => {eff i k "lv"})).{cnt})"),
   mkOp [list, u64] u64 (a2 fun l k => s!"((({l}).map (fun (lv : UInt64) => {eff i k "lv"})).{cnt})"),
   mkOp [list, u64] u64 (a2 fun l k => s!"((({l}).filter (fun (lv : UInt64) => ({eff i k "lv"}) % 2 == 0)).length.toUInt64)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"((({xs}).filter (fun (lv : UInt64) => ({eff i k "lv"}) % 2 == 0)).size.toUInt64)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"(({xs}).foldl (fun (c : UInt64) (lv : UInt64) => let _ := {eff i k "lv"}; c + 1) 0)"),
   mkOp [list, u64] u64 (a2 fun l k => s!"(({l}).foldl (fun (c : UInt64) (lv : UInt64) => let _ := {eff i k "lv"}; c + 1) 0)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"(if ({xs}).any (fun (lv : UInt64) => ({eff i k "lv"}) == 3) then (1 : UInt64) else 0)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"(if ({xs}).all (fun (lv : UInt64) => ({eff i k "lv"}) != 3) then (1 : UInt64) else 0)"),
   mkOp [list, u64] u64 (a2 fun l k => s!"(if ({l}).any (fun (lv : UInt64) => ({eff i k "lv"}) == 3) then (1 : UInt64) else 0)"),
   mkOp [list, u64] u64 (a2 fun l k => s!"(if ({l}).all (fun (lv : UInt64) => ({eff i k "lv"}) != 3) then (1 : UInt64) else 0)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"((({xs}).mapIdx (fun (li : Nat) (lv : UInt64) => {eff i k "(lv + li.toUInt64)"})).{cnt})"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"((Array.zipWith (fun (lv lw : UInt64) => {eff i k "(lv + lw)"}) ({xs}) ({xs})).{cnt})"),
   mkOp [opt, u64] u64 (a2 fun o k => s!"(match ({o}).map (fun (lv : UInt64) => {eff i k "lv"}) with | some _ => (1 : UInt64) | none => 0)"),
   mkOp [nat, u64] u64 (a2 fun n k => s!"((List.range ({n} % 7)).map (fun (li : Nat) => {eff i k "li.toUInt64"})).length.toUInt64"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"(let lr := ({xs}).foldl (fun (c : UInt64) (lv : UInt64) => c + {eff i k "lv"}) 0; if lr == 12345 then (1 : UInt64) else 2)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"(let lr := ({xs}).map (fun (lv : UInt64) => {eff i k "lv"}); lr.size.toUInt64)"),
   mkOp [arr, u64] u64 (a2 fun xs k => s!"(let lr := ({xs}).map (fun (lv : UInt64) => {eff i k "lv"}); lr.size.toUInt64 + lr.foldl (· + ·) 0)")]

def opTable : List Op :=
  let un (t r : Ty) (f : String → String) : Op := ⟨[.sc t], .sc r, fun | [a] => f a | _ => ""⟩
  let bin (t r : Ty) (s : String) : Op := ⟨[.sc t, .sc t], .sc r, fun | [a, b] => s!"({a} {s} {b})" | _ => ""⟩
  let ints := Ty.all.filter isInt
  (ints.flatMap fun t =>
    ["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"].map (bin t t ·) ++
    ["<", "<=", "==", "!="].map (bin t .bool ·) ++
    (ints.filter (· != t)).map fun u => un t u (s!"({·}).to{tyName (.sc u)}")) ++
  ["+", "-", "*", "/"].map (bin .f64 .f64 ·) ++ ["<", "<=", "=="].map (bin .f64 .bool ·) ++
  ["sqrt", "sin", "floor", "abs", "exp"].map (fun f => un .f64 .f64 (s!"(Float.{f} {·})")) ++
  [un .f64 .f64 (s!"(-{·})"), un .u64 .f64 (s!"({·}).toFloat"), un .f64 .u64 (s!"({·}).toBits"),
   un .u64 .f64 (s!"(Float.ofBits {·})")] ++
  ints.map (fun u => un .f64 u (s!"({·}).to{tyName (.sc u)}")) ++
  ["+", "-", "*", "/"].map (bin .f32 .f32 ·) ++ ["<", "<=", "=="].map (bin .f32 .bool ·) ++
  ["sqrt", "sin", "floor", "abs", "exp"].map (fun f => un .f32 .f32 (s!"(Float32.{f} {·})")) ++
  [un .f32 .f32 (s!"(-{·})"), un .u32 .f32 (s!"(Float32.ofBits {·})"), un .f32 .u32 (s!"({·}).toBits"),
   un .f32 .f64 (s!"({·}).toFloat"), un .f64 .f32 (s!"({·}).toFloat32")] ++
  ints.map (fun u => un .f32 u (s!"({·}).to{tyName (.sc u)}")) ++
  ints.map (fun u => un u .f32 (s!"({·}).toFloat32")) ++
  [bin .bool .bool "&&", bin .bool .bool "||", bin .bool .bool "^^", bin .bool .bool "!=",
   un .bool .bool (s!"(!{·})")] ++ heapOps ++ strideOps ++ signedOps ++ intOps ++ sumOps ++ mapMOps ++ effOps

structure Fn where
  name : String
  params : List FTy
  ret : FTy
  io : Bool := false
  deriving Inhabited

abbrev Env := List (String × FTy)

def specialBits : List UInt64 := [0, 1, 2, 3, 7, 255, 256, 65535, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
  0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000,
  0x3FF0000000000000, 0xBFF0000000000000, 0x4340000000000000]

def bits : G UInt64 := do
  if (← below 3) == 0 then pick specialBits
  else do let w ← nextW; return w >>> ((← below 8) * 8).toUInt64

def litS (dyn : Bool) (t : Ty) : G String := do
  let s ← match t with
    | .bool => pure (if (← below 2) == 0 then "false" else "true")
    | .f64 =>
      match ← below 3 with
      | 0 => pure s!"(Float.ofBits {← bits})"
      | 1 => pure s!"({← pick ["2.5", "0.0", "3.0e-2", "1.0e10", "7.125"]} : Float)"
      | _ => pure s!"(Float.ofNat {← below 1000})"
    | .f32 =>
      match ← below 3 with
      | 0 => pure s!"(Float32.ofBits {(← bits) % 4294967296})"
      | 1 => pure s!"({← pick ["2.5", "0.0", "3.0e-2", "1.0e10", "7.125"]} : Float32)"
      | _ => pure s!"(Float32.ofNat {← below 1000})"
    | _ =>
      let b ← bits
      let m := if width t == 64 then b else b % (1 <<< width t).toUInt64
      pure s!"({m} : {tyName (.sc t)})"
  if !dyn then return s
  match t with
  | .bool => return s!"({s} != (z == 7))"
  | .f64 => return s!"(Float.ofBits (({s}).toBits ^^^ z))"
  | .f32 => return s!"(Float32.ofBits (({s}).toBits ^^^ z.toUInt32))"
  | .u64 => return s!"({s} ^^^ z)"
  | t@(.u8) | t@(.u16) | t@(.u32) | t@(.usize) | t@(.obj) | t@(.int) | t@(.struct ..) | t@(.arr _) | t@(.adt _) | t@(.sum _) | t@(.u128) => return s!"({s} ^^^ z.to{tyName (.sc t)})"

partial def lit (dyn : Bool) : FTy → G String
  | .sc t => litS dyn t
  | .h .nat => do
    let k ← below 1000
    let z := if dyn then " + z.toNat" else ""
    return if (← below 3) == 0 then s!"(1180591620717411303424 + {k}{z} : Nat)" else s!"({k}{z} : Nat)"
  | .h .pt => do return s!"(⟨{← litS dyn .u64}, {← litS dyn .f64}, {← litS dyn .u8}, {← lit dyn (.h .nat)}⟩ : Pt)"
  | .h .opt => do
    if (← below 3) == 0 then return "(none : Option UInt64)" else return s!"(some {← litS dyn .u64} : Option UInt64)"
  | .h .list => do return s!"([{", ".intercalate (← (List.range (← below 4)).mapM fun _ => litS dyn .u64)}] : List UInt64)"
  | .h .arr => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => litS dyn .u64)}] : Array UInt64)"
  | .h .bytes => do
    let xs ← (List.range (← below 4)).mapM fun _ => litS dyn .u8
    return xs.foldl (fun b x => s!"({b}.push {x})") "(ByteArray.emptyWithCapacity 4)"
  | .h .floats => do
    let xs ← (List.range (← below 4)).mapM fun _ => litS dyn .f64
    return xs.foldl (fun b x => s!"({b}.push {x})") "(FloatArray.emptyWithCapacity 4)"
  | .h .pts => do
    let ps ← (List.range (← below 4)).mapM fun _ => lit dyn (.h .pt)
    return ps.foldl (fun a p => s!"({a}.push {p})") "(#[] : Array Pt)"
  | .h .pair => do return s!"(({← litS dyn .u64}, {← litS dyn .f64}) : UInt64 × Float)"
  | .h .shape => do
    match ← below 3 with
    | 0 => return s!"(Shape.circle {← litS dyn .f64})"
    | 1 => return s!"(Shape.rect {← litS dyn .u32} {← litS dyn .u32} {← lit dyn (.h .nat)})"
    | _ => return "Shape.empty"
  | .h .str => do return s!"(\"{← pick ["", "a", "héllo", "k\\n\\\"", "??/", "😀 x"]}\" : String)"
  | .h .q => do return s!"(⟨{← litS dyn .u64}, {← litS dyn .f64}, {← litS dyn .u8}, {← litS dyn .bool}⟩ : Q)"
  | .h .arrq => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .q))}] : Array Q)"
  | .h .arrf => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => litS dyn .f64)}] : Array Float)"
  | .h .arrp => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .pair))}] : Array (UInt64 × Float))"
  | .h .i8 => do return s!"({← litS dyn .u8}).toInt8"
  | .h .i16 => do return s!"({← litS dyn .u16}).toInt16"
  | .h .i32 => do return s!"({← litS dyn .u32}).toInt32"
  | .h .i64 => do return s!"({← litS dyn .u64}).toInt64"
  | .h .arrf32 => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => litS dyn .f32)}] : Array Float32)"
  | .h .arri64 => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .i64))}] : Array Int64)"
  | .h .v => do return s!"(⟨{← litS dyn .f32}, {← lit dyn (.h .i32)}, {← lit dyn (.h .i8)}, {← litS dyn .u16}⟩ : V)"
  | .h .int => do
    let b ← pick ["0", "1", "2147483647", "2147483648", "4611686018427387903", "4611686018427387904", "9223372036854775807",
      "9223372036854775808", "18446744073709551616", "3000000000", "7", "1000000007"]
    let b2 ← pick ["", "-"]
    if (← below 3) == 0 then return s!"(({b2}{b} : Int) + Int.ofNat ({← litS dyn .u8}).toNat)" else return s!"({b2}{b} : Int)"
  | .h .arrint => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .int))}] : Array Int)"
  | .h .optint => do if (← below 3) == 0 then return "(none : Option Int)" else return s!"(some {← lit dyn (.h .int)} : Option Int)"
  | .h .w => do return s!"(⟨{← lit dyn (.h .int)}, {← litS dyn .u64}, {← lit dyn (.h .int)}⟩ : W)"
  | .h .nn => do return s!"(({← lit dyn (.h .nat)}, {← lit dyn (.h .nat)}) : Nat × Nat)"
  | .h .sn => do return s!"(({← lit dyn (.h .str)}, {← lit dyn (.h .nat)}) : String × Nat)"
  | .h .e => do return s!"(⟨{← lit dyn (.h .nat)}, {← lit dyn (.h .str)}, {← lit dyn (.h .nat)}⟩ : E)"
  | .h .arrnn => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .nn))}] : Array (Nat × Nat))"
  | .h .arrsn => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .sn))}] : Array (String × Nat))"
  | .h .arre => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .e))}] : Array E)"
  | .h .ex => do if (← below 3) == 0 then return s!"(Except.error {← lit dyn (.h .str)} : Except String UInt64)" else return s!"(Except.ok {← litS dyn .u64} : Except String UInt64)"
  | .h .optn => do if (← below 3) == 0 then return "(none : Option Nat)" else return s!"(some {← lit dyn (.h .nat)} : Option Nat)"
  | .h .opts => do if (← below 3) == 0 then return "(none : Option String)" else return s!"(some {← lit dyn (.h .str)} : Option String)"
  | .h .optq => do if (← below 3) == 0 then return "(none : Option Q)" else return s!"(some {← lit dyn (.h .q)} : Option Q)"
  | .h .optarr => do if (← below 3) == 0 then return "(none : Option (Array UInt64))" else return s!"(some {← lit dyn (.h .arr)} : Option (Array UInt64))"
  | .h .u => do
    match ← below 3 with
    | 0 => return "U.nil"
    | 1 => return s!"(U.txt {← lit dyn (.h .str)} {← lit dyn (.h .nat)})"
    | _ => return s!"(U.pt {← lit dyn (.h .pt)})"
  | .h .exo => do
    if (← below 3) == 0 then return s!"(Except.error {← lit dyn (.h .str)} : Except String (Option UInt64))"
    else return s!"(Except.ok {← lit dyn (.h .opt)} : Except String (Option UInt64))"
  | .h .hs => do return s!"(⟨{← lit dyn (.h .opt)}, {← lit dyn (.h .ex)}, {← litS dyn .u64}⟩ : HS)"
  | .h .node => do return s!"(hjMk {← litS dyn .u64})"
  | .h .so => do
    let o ← if (← below 3) == 0 then pure "none" else do pure s!"some (toString {← lit dyn (.h .nat)})"
    return s!"(⟨{o}, {← lit dyn (.h .nat)}⟩ : SO)"
  | .h .arrso => do return s!"(#[{", ".intercalate (← (List.range (← below 4)).mapM fun _ => lit dyn (.h .so))}] : Array SO)"
  | .h .map => do
    let kvs ← (List.range (← below 4)).mapM fun _ => do return (← litS dyn .u64, ← litS dyn .u64)
    return kvs.foldl (fun m (k, v) => s!"({m}.insert {k} {v})") "({} : Std.HashMap UInt64 UInt64)"

mutual
partial def expr (fns : List Fn) (env : Env) (t : FTy) (d : Nat) : G String := do
  let vars := env.filter (·.2 == t)
  let stress ← read
  let ops := ((if stress then opTable ++ stressOps ++ stressOps ++ stressOps else opTable)).filter (·.ret == t)
  let calls := fns.filter fun f => f.ret == t && !f.io
  let r ← below 10
  let nodes := env.filter (·.2 == .h .node)
  let viaNode := (← below 3) == 0
  if t == .h .nat && d > 0 && viaNode && !nodes.isEmpty then
    let e := (← pick nodes).1
    return ← pick [s!"(hjSkip {e} {d})", s!"(hjPick {e} {d}).2", s!"(hjSkip {e} {d} + hjSkip {e} 1 + (hjSum {e}).toNat)"]
  if d == 0 || r < 2 then
    if !vars.isEmpty && (← below 4) != 0 then return (← pick vars).1 else lit false t
  else if r < 3 && !vars.isEmpty then return (← pick vars).1
  else if r < 4 then
    return s!"(if {← expr fns env (.sc .bool) (d-1)} then {← expr fns env t (d-1)} else {← expr fns env t (d-1)})"
  else if r < 6 && !calls.isEmpty then
    let f ← pick calls
    let as ← f.params.mapM (expr fns env · (d-1))
    return s!"({f.name} {" ".intercalate as})"
  else
    let op ← pick ops
    return op.fmt (← op.args.mapM (expr fns env · (d-1)))
end

def randTy : G FTy := do
  if (← below 2) == 0 then return .sc (← pick Ty.all) else return .h (← pick ((← read) |> fun stress => if stress then HTy.all else HTy.all.filter (· != .pts)))

def lets (fns : List Fn) (env : Env) (k : Nat) : G (String × Env) := do
  let mut s := ""; let mut env := env
  for i in [0:k] do
    let v := s!"v{i}"
    if (← read) && (← below 2) == 0 then
      let op ← pick stressOps
      s := s ++ s!"  let {v} : {tyName op.ret} := {op.fmt (← op.args.mapM (expr fns env · 2))}\n"
      env := (v, op.ret) :: env
      continue
    let t ← randTy
    s := s ++ s!"  let {v} : {tyName t} := {← expr fns env t 3}\n"
    env := (v, t) :: env
  return (s, env)

def paramsStr (ps : List (String × FTy)) : String :=
  " ".intercalate (ps.map fun (n, t) => s!"({n} : {tyName t})")

def genExtras (pre : String) : G (List String × List String × List String × String) := do
  let k1 ← below 50; let k2 ← below 9
  let poly := [
    s!"@[noinline] def {pre}polyS (z : UInt64) : UInt64 :=\n  let s := hIdM 1 (z + {k1})\n  s + (hIdM 1 hApp) (hAdd3 z {k2}) z\n",
    s!"@[noinline] def {pre}polyQ (z : UInt64) : UInt64 :=\n  let q := hIdK 1 (Q.mk z 1.5 3 true)\n  q.a + q.c.toUInt64 + q.b.toUInt64 + (hIdK 1 hApp) (hAdd3 z {k1}) z\n",
    s!"@[noinline] def {pre}polyA (z : UInt64) : UInt64 :=\n  let ar := hSel (z % 2 == 0) (hIdJ 1 #[z, z + 1, z * 3]) #[z]\n  ar.size.toUInt64 + (hIdJ 1 hApp) (hAdd3 z {k2}) z\n",
    s!"@[noinline] def {pre}polyP (z : UInt64) : UInt64 :=\n  let pr := hIdN 1 ((some \"k\" : Option String), z.toNat % 7)\n  \
      (match pr.1 with | some p => p.length | none => 2).toUInt64 + pr.2.toUInt64 + (hIdN 1 hApp) (hAdd3 z {k1}) z\n",
    s!"@[noinline] def {pre}polyC (z : UInt64) : UInt64 := (hIdN {k2 % 2 + 1} hApp) (hAdd3 z {k1}) z + (hSel (z % 3 == 0) hApp hApp) (hAdd3 z 1) z\n",
    s!"@[noinline] def {pre}polyAll (z : UInt64) : UInt64 := {pre}polyS z + {pre}polyQ z + {pre}polyA z + {pre}polyP z + {pre}polyC z + {pre}polyS (z + 1) + {pre}polyP (z + 1) + \
      (hIdX 1 z) + (hIdX 1 (Q.mk z 2.5 1 false)).a + (hIdX 1 #[z]).size.toUInt64 + (hIdX 1 hApp) (hAdd3 z 3) z + (hIdX 1 (some \"k\", z.toNat % 5)).2.toUInt64\n"]
  let A := "(#[1, 2, 3, 4] : Array UInt64)"
  let cps : List (String × String × String × String) := [
    ("fa", "FloatArray", "(FloatArray.emptyWithCapacity 4).push (Float.sin 2.5 + z.toFloat)", "(V).data.map Float.toBits"),
    ("fb", "FloatArray", "((FloatArray.emptyWithCapacity 4).push 1.5).push (z.toFloat)", "(V).data.map Float.toBits"),
    ("ba", "ByteArray", "(ByteArray.emptyWithCapacity 4).push z.toUInt8", "(V).toList"),
    ("ap", "Array UInt64", s!"{A}.push z", "V"),
    ("as", "Array UInt64", s!"{A}.set! (z.toNat % 3) z", "V"),
    ("aw", "Array UInt64", s!"{A}.swapIfInBounds 0 (z.toNat % 4)", "V"),
    ("ao", "Array UInt64", s!"{A}.pop", "V"),
    ("ac", "Array UInt64", s!"{A} ++ #[z]", "V"),
    ("ak", "Array UInt64", s!"hCons {A} z", "V"),
    ("sp", "String", "\"abc\".push (Char.ofNat (97 + z.toNat % 20))", "V"),
    ("sa", "String", "\"abc\" ++ toString z", "V")]
  let defs := cps.map fun (n, t, b, _) => s!"@[noinline] def {pre}cp{n} (z : UInt64) : {t} := {b}\n"
  let use := cps.map fun (n, _, _, sh) =>
    let shw := fun (v : String) => sh.replace "V" v
    s!"  let a{n} := {pre}cp{n} z\n  let b{n} := {pre}cp{n} (z + 1)\n  let r := r ++ s!\"{n} \{{shw s!"a{n}"}} \{{shw s!"b{n}"}}\"\n"
  let useSrc := s!"@[noinline] def {pre}cpUse (z : UInt64) : String :=\n  let r := \"\"\n{"".intercalate use}  r\n"
  let mb := s!"  IO.println s!\"{pre}poly: " ++ "{" ++ pre ++ "polyAll z} {" ++ pre ++ "polyAll (z + 2)}\"\n  IO.println s!\"" ++ pre
    ++ "cpUse: {" ++ pre ++ "cpUse z} {" ++ pre ++ "cpUse (z + 1)}\"\n"
  return (poly.map (·.splitOn " " |>.drop 2 |>.head!) ++ cps.map (fun (n, _, _, _) => s!"{pre}cp{n}") ++ [s!"{pre}cpUse"],
    poly.take 5 ++ defs, [poly[5]!, useSrc], mb)

def genFn1 (pre : String) (fns : List Fn) (k : Nat) : G (String × Fn × Bool) := do
  let ps ← (List.range (1 + (← below 3))).mapM fun i => do return (s!"a{i}", ← randTy)
  let ps := if (← below 4) == 0 then ps ++ [(s!"a{ps.length}", .h .node)] else ps
  let ret ← randTy
  let name := s!"{pre}f{k}"
  if (← below 3) == 0 then
    let loopPs := [("i", u64), ("n", u64), ("acc", ret)] ++ ps
    let (ls, env) ← lets fns loopPs.toArray.toList (← below 3)
    let step ← expr fns env ret 3
    let args := " ".intercalate (ps.map (·.1))
    let src := s!"partial def {pre}l{k} {paramsStr loopPs} : {tyName ret} :=\n{ls}  \
      if i < n then {pre}l{k} (i + 1) n {step} {args} else acc\n\n@[noinline] def {name} (x : UInt64) \
      (acc0 : {tyName ret}) {paramsStr ps} : {tyName ret} := {pre}l{k} 0 (x % 12) acc0 {args}\n"
    return (src, { name, params := u64 :: ret :: ps.map (·.2), ret }, ps.all fun p => (ls ++ step).contains p.1.back)
  else
    let lent ← below 4
    let (bty, rd) ← pick [(FTy.h .arr, "bp.size.toUInt64 + bp.getD 0 0"), (.h .str, "bp.length.toUInt64"), (.h .node, "hjSum bp"),
      (.h .node, "(hjSkip bp 3).toUInt64"), (.h .node, "(hjPick bp 1).2.toUInt64")]
    let env0 := if lent == 0 then ps ++ [("bv", u64)] else ps
    let (ls, env) ← lets fns env0 (1 + (← below 4))
    let body ← expr fns env ret 3
    let pre0 := if lent == 0 then s!"  let bv : UInt64 := {rd}\n" else ""
    let sig := if lent == 0 then s!"{paramsStr ps} (bp : @& {tyName bty})" else paramsStr ps
    let fps := if lent == 0 then ps ++ [("bp", bty)] else ps
    return (s!"@[noinline] def {name} {sig} : {tyName ret} :=\n{pre0}{ls}  {body}\n",
      { name, params := fps.map (·.2), ret }, ps.all fun p => (ls ++ body).contains p.1.back)

def genIoFn (pre : String) (fns : List Fn) (k : Nat) : G (String × Fn) := do
  let ps ← (List.range (← below 3)).mapM fun i => do return (s!"a{i}", ← randTy)
  let ret ← randTy
  let name := s!"{pre}f{k}"
  let env0 := [("i", u64)] ++ ps
  let ind (s : String) := "\n".intercalate ((s.splitOn "\n").map fun l => if l.isEmpty then l else "  " ++ l)
  let update ← if (← below 2) == 0 then do
      let (ls, env) ← lets fns (("acc", ret) :: env0) (← below 3)
      pure s!"    let acc ← r.get\n{ind ls}    r.set {← expr fns env ret 3}\n"
    else
      pure s!"    r.modify fun acc => {← expr fns (("acc", ret) :: env0) ret 3}\n"
  let throw1 := s!"    if ({← expr fns env0 (.sc .bool) 2}) && i % 5 == {← below 6} then throw (IO.userError msg)\n"
  let cellUp := s!"    cell.modify (· + {← expr fns env0 u64 2})\n"
  let body := if (← below 2) == 0 then update ++ throw1 ++ cellUp else cellUp ++ throw1 ++ update
  let src := s!"@[noinline] def {name} (x : UInt64) (r : IO.Ref {tyName ret}) (cell : IO.Ref UInt64) (msg : String) \
    {paramsStr ps} : IO {tyName ret} := do\n  for j in [0:(x % 12).toNat] do\n    let i : UInt64 := j.toUInt64\n{body}  \
    try\n    let v ← r.get\n    if (← cell.get) % 3 == {← below 3} then throw (IO.userError msg)\n    return v\n  \
    catch _ => r.get\n"
  return (src, { name, params := ps.map (·.2), ret, io := true })

def genFn (pre : String) (fns : List Fn) (k : Nat) : G (String × Fn) := do
  if (← below 4) == 0 then return ← genIoFn pre fns k
  let (s, f, _) ← genFn1 pre fns k
  return (s, f)

def showRes (t : FTy) (r : String) : String :=
  match t with
  | .sc .f64 | .sc .f32 => s!"({r}).toBits"
  | .h .v | .h .w | .h .e | .h .u | .h .hs | .h .so => s!"({r}).show"
  | .h .optq => s!"(({r}).map Q.show)"
  | .h .arre => s!"(({r}).toList.map E.show)"
  | .h .arrso => s!"(({r}).toList.map SO.show)"
  | .h .arrf32 => s!"(({r}).toList.map Float32.toBits)"
  | .h .pt | .h .shape | .h .q => s!"({r}).show"
  | .h .arrq => s!"(({r}).toList.map Q.show)"
  | .h .arrf => s!"(({r}).toList.map Float.toBits)"
  | .h .arrp => s!"(({r}).toList.map fun p => (p.1, p.2.toBits))"
  | .h .bytes => s!"({r}).toList"
  | .h .floats => s!"(({r}).data.map Float.toBits)"
  | .h .pair => s!"(({r}).1, ({r}).2.toBits)"
  | .h .map => s!"(({r}).toList)"
  | .h .pts => s!"(({r}).toList.map Pt.show)"
  | .h .node => s!"(hjSum ({r}))"
  | .sc (.bool) | .sc (.u8) | .sc (.u16) | .sc (.u32) | .sc (.u64) | .sc (.usize) | .sc (.obj) | .sc (.int) | .sc (.struct ..) | .sc (.arr _) | .sc (.adt _) | .sc (.sum _) | .sc (.u128) | .h _ => r

partial def genEarly (pre : String) : G (List String × String × String) := do
  let rec_ := (← below 2) == 0
  let nat := (← below 2) == 0
  let tn := if nat then "Nat" else "UInt64"
  let tv (v : String) : String := if nat then s!"{v}.toUInt64" else v
  let el : G String := do
    match ← below 4 with
    | 0 => return if nat then "i" else "i.toUInt64"
    | 1 => let c ← below 5; return if nat then s!"(i + {c})" else s!"(i.toUInt64 * {1 + c})"
    | 2 => let c ← below 50; return if nat then s!"(m.toNat % {2 + c})" else s!"(m * {1 + c % 4})"
    | _ => return s!"({← below 1000} : {tn})"
  let cond : G String := do
    match ← below 7 with
    | 0 => return "q" | 1 => return "!q" | 2 => return "r"
    | 3 => return s!"i == {← below 8}"
    | 4 => return s!"i % {2 + (← below 3)} == {← below 2}"
    | 5 => return s!"m % 3 == {← below 3}"
    | _ => return s!"p % 2 == {← below 2}"
  let accArg (accs : List String) : G String := do
    match ← below 4 with
    | 0 => return s!"({← pick accs}.push {← el})"
    | 1 => return s!"(if {← cond} then {← pick accs} else {← pick accs}.push {← el})"
    | _ => pick accs
  let self (a : String) : String := s!"{pre}e0 {a} p q r i"
  let exit (ind : String) (accs : List String) : G String := do
    if rec_ then return s!"{ind}return {self (← accArg accs)}\n"
    match ← below 4 with
    | 0 => return s!"{ind}break\n" | 1 => return s!"{ind}continue\n"
    | 2 => return s!"{ind}return {← accArg accs}\n"
    | _ => return s!"{ind}acc := {← accArg accs}\n{ind}break\n"
  let rec stmts (ind : String) (d : Nat) (accs : List String) (j : Nat) (cnt : Nat) : G (String × Nat) := do
    match cnt with
    | 0 => return ("", j)
    | cnt + 1 =>
      let (s, accs', j') ← match ← below 6 with
        | 0 | 1 => pure (s!"{ind}let a{j} := {← pick accs}.push {← el}\n", s!"a{j}" :: accs, j + 1)
        | 2 => pure (s!"{ind}let a{j} := {← pick accs}.set! (i % {1 + (← below 4)}) {← el}\n", s!"a{j}" :: accs, j + 1)
        | 3 => pure (s!"{ind}if {← cond} then\n{← exit (ind ++ "  ") accs}", accs, j)
        | 4 => pure (s!"{ind}m := m {← pick ["+", "*", "^^^"]} {1 + (← below 9)}\n", accs, j)
        | _ =>
          if d == 0 then pure (s!"{ind}if {← cond} then\n{← exit (ind ++ "  ") accs}", accs, j) else
          let (b, j2) ← stmts (ind ++ "  ") (d - 1) accs j (1 + (← below 3))
          let last ← if (← below 2) == 0 then exit (ind ++ "  ") accs else pure s!"{ind}  m := m + {← below 7}\n"
          pure (s!"{ind}if {← cond} then\n{b}{last}", accs, j2)
      let (rest, j2) ← stmts ind d accs' j' cnt
      return (s ++ rest, j2)
  let (body, _) ← stmts "    " 2 ["acc"] 0 (2 + (← below 4))
  let fin ← accArg ["acc"]
  let src ← if rec_ then
      pure s!"def {pre}e0 (acc : Array {tn}) (p : UInt64) (q r : Bool) : Nat → Array {tn}\n  | 0 => acc\n  | i + 1 => Id.run do\n    \
        let mut m : UInt64 := p + i.toUInt64\n{body}    return {self fin}\n"
    else
      pure s!"@[noinline] def {pre}e0 (n : Nat) (p : UInt64) (q r : Bool) : Array {tn} := Id.run do\n  let mut acc : Array {tn} := #[]\n  \
        let mut m : UInt64 := p\n  for i in [0:n] do\n{body}    acc := {fin}\n  return acc\n"
  let call := if rec_ then s!"{pre}e0 #[] p q r (x % 20).toNat" else s!"{pre}e0 (x % 20).toNat p q r"
  let cons ← match ← below 5 with
    | 0 => pure s!"(({call}).foldl (· + ·) 0){if nat then ".toUInt64" else ""}"
    | 1 => pure s!"(({call}).foldl (fun (c : UInt64) _ => c + 1) 0)"
    | 2 => pure s!"(({call}).foldl (fun (c : UInt64) (v : {tn}) => c * 31 + {tv "v"}) 7)"
    | 3 => pure s!"((({call}).map (· * 3 + 1)).foldl (· + ·) 0){if nat then ".toUInt64" else ""}"
    | _ => pure s!"((({call}).map (fun (v : {tn}) => {tv "v"} + {← below 9})).foldl (fun (c : UInt64) v => c ^^^ (v * 7)) 1)"
  let src := src ++ s!"@[noinline] def {pre}g0 (x p : UInt64) (q r : Bool) : UInt64 := {cons}\n\n"
  let mut mb := ""
  for _ in [0:8] do
    mb := mb ++ s!"  IO.println s!\"{pre}g0: \{{pre}g0 {← litS true .u64} {← litS true .u64} {← litS true .bool} {← litS true .bool}}\"\n"
  return ([s!"{pre}e0", s!"{pre}g0"], src, mb)

def genReplay (pre : String) : G (List String × String × String) := do
  let bases := [2 ^ 20, 2 ^ 30 - 4, 2 ^ 31 - 4, 2 ^ 32 - 4, 2 ^ 40, 2 ^ 50 + 1, 2 ^ 61 - 1, 2 ^ 61 + 3, 2 ^ 62 - 4, 2 ^ 63 - 4, 2 ^ 64 - 4, 2 ^ 64 + 5]
  let bs ← (List.range (3 + (← below 5))).mapM fun _ => pick bases
  let elt : G String := do
    match ← below 6 with
    | 0 => return s!"x * x + {← below 9}"
    | 1 => return s!"x <<< {1 + (← below 40)}"
    | 2 => return s!"x * {2 + (← below 100000)} + {← below 99}"
    | 3 => return s!"(x <<< {1 + (← below 30)}) - x / {2 + (← below 5)}"
    | 4 => return s!"x + (x >>> {1 + (← below 3)})"
    | _ => return s!"x - {← below 9}"
  let inl : G String := do return if (← below 2) == 0 then "@[noinline] " else ""
  let src := s!"{← inl}def {pre}w0 (c : Nat) : List Nat := (List.range {1 + (← below 6)}).map fun i => let x := c + i; {← elt}\n\
    {← inl}def {pre}w1 (c : Nat) : Array Nat := (Array.range {1 + (← below 6)}).map fun i => let x := c + i * {1 + (← below 3)}; {← elt}\n\
    {← inl}def {pre}w2 (c : Nat) : Nat × Nat := let x := c; ({← elt}, c + {← below 9})\n"
  let load : G String := do
    match ← below 6 with
    | 0 => return s!"({pre}w0 c).headD 0 + c"
    | 1 => return s!"({pre}w0 c).foldl (· + ·) {← below 9}"
    | 2 => return s!"({pre}w1 c)[{← below 7}]! * {1 + (← below 3)} + {← below 9}"
    | 3 => return s!"({pre}w1 c).foldl max 0 - c"
    | 4 => let v := s!"({pre}w2 c)"; return s!"{v}.1 + {v}.2 * {1 + (← below 3)}"
    | _ => return s!"({pre}w0 (c + {← below 9})).getD {← below 4} c / {1 + (← below 7)}"
  let stmt (j : Nat) : G String := do
    let k ← if j % 2 == 0 then pick [0, 1, 4, 7] else pick [2, 3, 5, 6, 8]
    match k with
    | 0 => return s!"    IO.println s!\"{pre}r0 {j} \{c % {1 + (← below 1000)}} \{← cell.get}\"\n"
    | 1 => return s!"    cell.modify (· + c % {1 + (← below 1000)} + 1)\n"
    | 2 => return s!"    cell.modify (· + ({← load}) % {2 + (← below 1000)})\n"
    | 3 => return s!"    if {← load} > c * {1 + (← below 3)} then IO.println \"{pre}r0 {j} big\" else cell.modify (· + {1 + (← below 9)})\n"
    | 4 => return s!"    IO.println s!\"{pre}r0 {j} \{{pre}w{← below 2} (c + {← below 9})}\"\n"
    | 5 => return s!"    match {pre}w0 c with\n    | v :: _ => IO.println s!\"{pre}r0 {j} \{v + c * {1 + (← below 3)}}\"\n    | [] => cell.modify (· + 1)\n"
    | 6 => return s!"    let p{j} := {pre}w2 c\n    IO.println s!\"{pre}r0 {j} \{p{j}.1 + p{j}.2 + {← below 9}}\"\n"
    | 7 => return s!"    for v in {pre}w{← below 2} c do\n      IO.println s!\"{pre}r0 {j} \{v + {← below 9}}\"\n"
    | _ => return s!"    IO.println s!\"{pre}r0 {j} \{{← load}}\"\n"
  let ss ← (List.range (3 + (← below 5))).mapM stmt
  let src := src ++ s!"@[noinline] def {pre}r0 (n : Nat) (cell : IO.Ref Nat) : IO Unit := do\n  for b in {bs} do\n    let c := b + n\n{String.join ss}"
  let mb := s!"  let cell ← IO.mkRef {← below 9}\n  {pre}r0 (z.toNat + {← below 9}) cell\n  IO.println s!\"{pre}r0 cell \{← cell.get}\"\n"
  return ([s!"{pre}r0"], src ++ "\n", mb)

def genFns (pre : String) : G (List String × List String × String) := do
  let n := 2 + (← below 4)
  let mut fns : List Fn := []; let mut src := []
  let (xds, xpre, xpost, xmain) ← genExtras pre
  for k in [0:n] do
    let (s, f) ← genFn pre fns k
    src := src ++ [s ++ "\n"]; fns := f :: fns
  let mut mainBody := xmain
  for f in fns.reverse do
    for _ in [0:8] do
      if f.io then
        let as ← f.params.mapM (lit true)
        mainBody := mainBody ++ s!"  let r ← IO.mkRef {← lit true f.ret}\n  let c ← IO.mkRef {← litS true .u64}\n  \
          try IO.println s!\"{f.name}: \{{showRes f.ret s!"← {f.name} {← litS true .u64} r c \"boom\" {" ".intercalate as}"}}\"\n  \
          catch e => IO.println s!\"{f.name}: caught \{e}\"\n  \
          IO.println s!\"{f.name}: ref \{{showRes f.ret "← r.get"}} cell \{← c.get}\"\n"
        continue
      let as ← f.params.mapM (lit true)
      mainBody := mainBody ++ s!"  IO.println s!\"{f.name}: \{{showRes f.ret s!"{f.name} {" ".intercalate as}"}}\"\n"
  let (eds, esrc, emb) ← genEarly pre
  let (rds, rsrc, rmb) ← genReplay pre
  return (fns.reverse.map (·.name) ++ xds ++ eds ++ rds, xpre ++ src ++ xpost ++ [esrc, rsrc], mainBody ++ emb ++ rmb)

def genParts (pre : String) : G (List String × String × String) := do
  let (ds, src, mb) ← genFns pre
  return (ds, "".intercalate src, mb)

def uA : String := "unique (Array UInt64)"

partial def aExpr (vs : List String) (d : Nat) : G String := do
  if d == 0 || (← below 3) == 0 then
    if (← below 3) == 0 then return s!"({← below 100} : UInt64)" else pick vs
  else
    let x ← aExpr vs (d - 1); let y ← aExpr vs (d - 1)
    return s!"({x} {← pick ["+", "*", "^^^", "-"]} {y})"

def aStep (pre : String) (k : Nat) (vs : List String) (m : Nat) (fresh : Bool) : G (String × List String × Bool) := do
  let e ← aExpr vs 2; let e2 ← aExpr vs 2
  let push := (s!"  let a := a.push {e}\n", ([] : List String), fresh)
  match ← below 9 with
  | 2 => return (s!"  let a := a.set! (({e}).toNat % 4) {e2}\n", [], fresh)
  | 3 => if k == 0 then return push else return (s!"  let a := {pre}f{← below k} a {e}\n", [], fresh)
  | 4 => return (s!"  let s{m} : UInt64 := a.size.toUInt64 + a.getD 0 0 + {e}\n", [s!"s{m}"], fresh)
  | 5 => return (s!"  let a := if {e} % 2 == 0 then a.push {e2} else a.set! 0 {e2}\n", [], fresh)
  | 6 => return (s!"  let s{m} : UInt64 := {pre}total a\n", [s!"s{m}"], fresh)
  | 7 => if k == 0 then return push else return (s!"  let a := {pre}loop a 0 ({e} % 5)\n", [], fresh)
  | 8 => if fresh then return (s!"  let (a, _) := {pre}h a (Array.replicate 2 {e})\n", [], false) else return push
  | _ => return push

def aSteps (pre : String) (k : Nat) (cnt : Nat) : G (String × List String) := do
  let mut s := s!"  let a := a.push {← aExpr ["n"] 1}\n"; let mut vs := ["n"]; let mut fresh := true
  for m in [0:cnt] do
    let (c, v, f) ← aStep pre k vs m fresh
    s := s ++ c; vs := vs ++ v; fresh := f
  return (s, vs)

def aBreaks : List (String × String) :=
  [("used-after", "unique.used-after-consume"), ("aliased", "unique.aliased-arg"), ("shared-param", "unique.shared.param"),
   ("field", "unique.shared.field"), ("retained", "unique.shared.retained"), ("join", "unique.shared.(join|param)")]

def genAnnotParts (pre : String) (brk : Bool) : G (List String × String × String × Option (String × String)) := do
  let n := 3 + (← below 3)
  let mut src := s!"@[noinline] def {pre}h (a : {uA}) (c : {uA}) : {uA} × {uA} := (a.push 1, c.push 2)\n\
    @[noinline] def {pre}total (xs : @& Array UInt64) : UInt64 := xs.foldl (· + ·) 0\n\n"
  let mut ds := [s!"{pre}h", s!"{pre}total"]
  let mut extra : List (Nat × String) := []
  let mut brkInfo := none
  for k in [0:n] do
    let (body, vs) ← aSteps pre k (1 + (← below 5))
    let e ← aExpr vs 2
    let mut ps := s!"(a : {uA}) (n : UInt64)"
    let mut tail := "  a\n"
    if brk && k == n - 1 then
      let (kind, id) ← pick aBreaks
      brkInfo := some (kind, id)
      match kind with
      | "used-after" => tail := s!"  let b := {pre}f0 a {e}\n  b.push (a.getD 3 5)\n"
      | "aliased" => tail := s!"  let (x, _) := {pre}h a a\n  x\n"
      | "shared-param" => ps := ps ++ " (s : Array UInt64)"; extra := (k, "arr") :: extra; tail := s!"  let b := {pre}f0 s {e}\n  let (x, _) := {pre}h b a\n  x\n"
      | "field" => ps := ps ++ " (p : Array UInt64 × UInt64)"; extra := (k, "pair") :: extra; tail := s!"  let b := {pre}f0 p.1 {e}\n  let (x, _) := {pre}h b a\n  x\n"
      | "retained" => tail := s!"  let r : UInt64 := (a.extract 0 1).size.toUInt64\n  a.push r\n"
      | _ => ps := ps ++ " (s : Array UInt64)"; extra := (k, "arr") :: extra
             tail := s!"  let a := if {e} % 2 == 0 then s else a.push {e}\n  let a := a.set! 0 {e}\n  a.push {e}\n"
    src := src ++ s!"@[noinline] def {pre}f{k} {ps} : {uA} :=\n{body}{tail}\n"
    ds := ds ++ [s!"{pre}f{k}"]
    if k == 0 then
      src := src ++ s!"@[noinline] partial def {pre}loop (acc : {uA}) (i m : UInt64) : {uA} :=\n  \
        if i < m then {pre}loop ({pre}f0 acc i) (i + 1) m else acc\n\n"
      ds := ds ++ [s!"{pre}loop"]
  let mut mb := ""
  for k in [0:n] do
    for _ in [0:6] do
      let elems ← (List.range (← below 4)).mapM fun _ => do return toString (← below 1000)
      let ex := match extra.lookup k with | some "arr" => " #[1, 2]" | some _ => " (#[3], 4)" | none => ""
      mb := mb ++ s!"  IO.println s!\"{pre}f{k}: \{({pre}f{k} #[{", ".intercalate elems}] {← below 1000}{ex}).toList}\"\n"
  return (ds, src, mb, brkInfo)

def annotHdr (ds : List String) (brk : String := "") : String :=
  s!"-- decls: {" ".intercalate ds}\n{brk}import Leaner.Annot\n@[extern \"hpl_live_blocks\"] opaque liveBlocks : IO Nat\nset_option linter.unusedVariables false\n"

def genAnnotBreak (seed : UInt64) : String :=
  let (ds, src, mb, b) := ((genAnnotParts "" true).run false).run' (seed * 0x9E3779B97F4A7C15 + 1)
  let (kind, id) := b.getD ("none", "none")
  s!"{annotHdr ds s!"-- break: {kind} {id}\n"}{src}def main : IO Unit := do\n{mb}"

def hdr (ds : List String) : String :=
  s!"-- decls: {" ".intercalate (ds ++ ["hApp", "hAppF", "hFirst", "hGo", "hGo2"] ++ hvDecls)}\n{prelude}set_option linter.unusedVariables false\n"

def genProgram : G String := do
  let (ds, src, mainBody) ← genParts ""
  return s!"{hdr ds}{src}def run (z : UInt64) : IO Unit := do\n{mainBody}\
    -- the second run must leave as many live heap blocks as it found (tests/Harness/live.c)\n\
    def main (args : List String) : IO Unit := do\n  let z := args.length.toUInt64\n  run z\n  \
    let a ← liveBlocks\n  run z\n  let b ← liveBlocks\n  \
    IO.println s!\"leak \{(b : Int) - a}\"\n"

def genBatch (stress : Bool) (seed count : Nat) (annot : Bool := false) : String := Id.run do
  let mut ds := []; let mut src := ""; let mut runs := ""; let mut mainB := ""
  for s in [seed:seed+count] do
    let (d, c, b) := if annot then
        (let (d, c, b, _) := ((genAnnotParts s!"s{s}" false).run false).run' (s.toUInt64 * 0x9E3779B97F4A7C15 + 1); (d, c, b))
      else ((genParts s!"s{s}").run stress).run' (s.toUInt64 * 0x9E3779B97F4A7C15 + 1)
    ds := ds ++ d; src := src ++ c
    runs := runs ++ s!"def run{s} (z : UInt64) : IO Unit := do\n{b}\n"
    mainB := mainB ++ s!"  run{s} z\n  let a ← liveBlocks\n  run{s} z\n  let b ← liveBlocks\n  IO.println s!\"s{s} leak \{(b : Int) - a}\"\n"
  return s!"{if annot then annotHdr ds else hdr ds}{src}{runs}def main (args : List String) : IO Unit := do\n  let z := args.length.toUInt64\n{mainB}"


def genSplit (stress : Bool) (seed count : Nat) : String := Id.run do
  let mut ds := []; let mut lib := ""; let mut usr := ""; let mut mainB := ""
  for s in [seed:seed+count] do
    let (d, c, b) := ((genFns s!"s{s}").run stress).run' (s.toUInt64 * 0x9E3779B97F4A7C15 + 1)
    let h := c.length / 2
    ds := ds ++ d; lib := lib ++ "".intercalate (c.take h)
    usr := usr ++ "".intercalate (c.drop h) ++ s!"def run{s} (z : UInt64) : IO Unit := do\n{b}\n"
    mainB := mainB ++ s!"  run{s} z\n  let a ← liveBlocks\n  run{s} z\n  let b ← liveBlocks\n  IO.println s!\"s{s} leak \{(b : Int) - a}\"\n"
  return s!"{hdr ds}{lib}-- user\nimport FuzzLib\nset_option linter.unusedVariables false\n{usr}def main (args : List String) : IO Unit := do\n  let z := args.length.toUInt64\n{mainB}"

inductive AT where
  | l | tr | mx | my | ro | q | p | a | ap | lt | lr
  deriving BEq, Inhabited

def AT.name : AT → String
  | .l => "List UInt64" | .tr => "Tr" | .mx => "Mx" | .my => "My" | .ro => "Ro" | .q => "Q" | .p => "P" | .a => "Array UInt64"
  | .ap => "Array P" | .lt => "List Tr" | .lr => "List Ro"

def AT.isByValue : AT → Bool
  | .q | .p => true
  | _ => false

def AT.sh (t : AT) (v : String) : String := match t with
  | .l | .a => s!"(toString {v})" | .tr => s!"({v}).sh" | .mx => s!"({v}).sh" | .my => s!"({v}).sh" | .ro => s!"({v}).sh" | .q => s!"({v}).sh"
  | .p => s!"({v}).sh" | .ap => s!"(toString (({v}).toList.map P.sh))" | .lt => s!"(toString (({v}).map Tr.sh))"
  | .lr => s!"(Ro.shs {v})"

def aSubjects : List AT := [.l, .tr, .mx, .my, .ro, .q, .lt, .ap, .p, .l, .tr, .mx]

def aBuild (t : AT) (s : String) : G String := do
  let n ← below 6; let d ← below 4
  return match t with
  | .l => s!"(mkL {n} {s})" | .tr => s!"(Tr.mk {d} {s})" | .mx => s!"(Mx.mk {d + 1} {s})" | .my => s!"(My.mk {d + 1} {s})" | .ro => s!"(Ro.mk {d} {s})"
  | .q => s!"(mkQ {n} {s})" | .p => s!"(mkP {n} {s})" | .a => s!"(mkP {n} {s}).xs" | .ap => s!"(mkQ {n} {s}).ps"
  | .lt => s!"[Tr.mk {d} {s}, Tr.mk {d / 2} ({s} + 1), .lf]" | .lr => s!"(Ro.mk {d + 1} {s}).kids"

def aReads : AT → List (String × AT × (String → String))
  | .l => [("tl", .l, (s!"({·}).tail")), ("tl", .l, fun v => s!"(match {v} with | _ :: t => t | [] => [])"), ("tl", .l, (s!"(({·}).drop 1)")),
           ("tl", .l, (s!"(({·}).tailD [])")), ("tl2", .l, (s!"({·}).tail.tail")), ("tl2", .l, fun v => s!"(match {v} with | _ :: _ :: t => t | _ => [])"),
           ("tl2", .l, (s!"(({·}).drop 2)"))]
  | .tr => [("l", .tr, fun v => s!"(match {v} with | .nd l _ _ => l | .lf => .lf)"), ("l", .tr, (s!"({·}).left")),
            ("r", .tr, fun v => s!"(match {v} with | .nd _ _ r => r | .lf => .lf)"), ("r", .tr, (s!"({·}).right")),
            ("ll", .tr, fun v => s!"(match {v} with | .nd (.nd l _ _) _ _ => l | _ => .lf)"), ("ll", .tr, (s!"({·}).left.left")),
            ("rl", .tr, fun v => s!"(match {v} with | .nd _ _ (.nd l _ _) => l | _ => .lf)")]
  | .mx => [("s0", .mx, fun v => s!"(match {v} with | .a _ t => t | .b t _ => t | .c t _ => t | _ => .e)"), ("s0", .mx, (s!"({·}).slot0")),
            ("s1", .mx, fun v => s!"(match {v} with | .c _ t => t | _ => .e)"), ("s1", .mx, (s!"({·}).slot1")),
            ("s0'", .mx, fun v => s!"(match {v} with | .a _ t | .b t _ => t | _ => .e)"),
            ("deep", .mx, fun v => s!"(match {v} with | .c (.b t _) _ => t | .b (.c _ u) _ => u | .a _ (.c _ t) => t | _ => .e)"),
            ("deep", .mx, (s!"({·}).slot1.slot1")), ("deep0", .mx, (s!"({·}).slot0.slot1"))]
  | .my => [("s0", .my, fun v => s!"(match {v} with | .c t _ => t | _ => .e)"), ("s0", .my, (s!"({·}).slot0")),
            ("s1", .my, fun v => s!"(match {v} with | .c _ t | .d _ t => t | _ => .e)"), ("s1", .my, (s!"({·}).slot1")),
            ("deep", .my, (s!"({·}).slot1.slot0"))]
  | .ro => [("kids", .lr, (s!"({·}).kids")), ("kids", .lr, fun v => s!"(match {v} with | .br cs _ => cs | .lv _ => [])"),
            ("k0", .ro, fun v => s!"(match {v} with | .br (c :: _) _ => c | r => r)"), ("k0", .ro, (s!"(({·}).kids.headD (.lv 0))"))]
  | .q => [("ps", .ap, (s!"({·}).ps")), ("l", .l, (s!"({·}).l")), ("p0", .p, (s!"(({·}).ps.getD 0 default)")), ("p0", .p, (s!"(({·}).ps[0]?.getD default)")),
           ("p0xs", .a, (s!"(({·}).ps.getD 0 default).xs"))]
  | .p => [("xs", .a, (s!"({·}).xs"))]
  | .ap => [("e0", .p, (s!"(({·}).getD 0 default)")), ("e0", .p, (s!"(({·})[0]?.getD default)")), ("e1", .p, (s!"(({·}).getD 1 default)")),
            ("e0xs", .a, (s!"(({·}).getD 0 default).xs"))]
  | .lt => [("hd", .tr, (s!"(({·}).headD .lf)")), ("hd", .tr, fun v => s!"(match {v} with | t :: _ => t | [] => .lf)"), ("tl", .lt, (s!"({·}).tail")),
            ("hdl", .tr, fun v => s!"(match {v} with | .nd l _ _ :: _ => l | _ => .lf)")]
  | .lr => [("hd", .ro, (s!"(({·}).headD (.lv 0))")), ("tl", .lr, (s!"({·}).tail"))]
  | .a => []

def aMuts (t : AT) (c v k : String) : List String := match t with
  | .l => [s!"{c}uIncL {v} {k}", s!"(({v}).map (· + {k}))", s!"(({v}).set 0 {k})", s!"{c}uIncL {v} {k}", s!"pIncL {v} {k}"]
  | .tr => [s!"{c}uIncTr {v} {k}", s!"{c}uMirTr {v}", s!"pIncTr {v} {k}", s!"{c}uIncTr {v} {k}"]
  | .mx => [s!"{c}uIncMx {v} {k}", s!"pIncMx {v} {k}", s!"{c}uIncMx {v} {k}"]
  | .my => [s!"pIncMy {v} {k}"]
  | .ro => [s!"pIncRo {v} {k}", s!"{c}uIncRo {v} {k}"]
  | .q => [s!"\{ {v} with ps := {c}uBumpPs ({v}).ps {k} }", s!"\{ {v} with ps := ({v}).ps.push (mkP 1 {k}) }", s!"\{ {v} with ps := ({v}).ps.map fun p => \{ p with n := p.n + 1 } }",
           s!"\{ {v} with l := {k} :: ({v}).l }", s!"\{ {v} with ps := ({v}).ps.modify 0 fun p => \{ p with xs := p.xs.setIfInBounds 0 {k} } }"]
  | .p => [s!"\{ {v} with xs := ({v}).xs.push {k} }", s!"pBumpP {v} {k}"]
  | .a => [s!"{c}uPushA {v} {k}", s!"(({v}).setIfInBounds 0 {k})", s!"(({v}).modify 0 (· + {k}))", s!"(({v}).map (· * 2))"]
  | .ap => [s!"(({v}).modify 0 fun p => \{ p with xs := p.xs.push {k} })", s!"(({v}).push (mkP 2 {k}))", s!"(({v}).setIfInBounds 0 (mkP 1 {k}))"]
  | .lt => [s!"(({v}).map (pIncTr · {k}))", s!"(({v}).set 0 .lf)", s!"(({v}).modify 1 ({c}uIncTr · {k}))"]
  | .lr => [s!"(({v}).map (pIncRo · {k}))", s!"({v}).reverse"]

def aJoin (t : AT) (a y : String) : Option String := match t with
  | .l => some s!"({a} ++ {y})" | .tr => some s!"(Tr.nd {a} 0 {y})" | .mx => some s!"(Mx.c {a} {y})" | .my => some s!"(My.c {a} {y})" | .lt => some s!"({a} ++ {y})"
  | .ro => some s!"(Ro.br [{a}, {y}] 1)" | .lr => some s!"({a} ++ {y})" | _ => none

def aPrelude : String := "import Leaner.Annot
@[extern \"hpl_live_blocks\"] opaque liveBlocks : IO Nat
set_option linter.unusedVariables false
inductive Tr where
  | lf
  | nd (l : Tr) (v : UInt64) (r : Tr)
  deriving Inhabited
/-- Object slot 1 is recursive in `c`, absent in `a` and `b`. -/
inductive Mx where
  | e
  | a (x : UInt64) (t : Mx)
  | b (t : Mx) (y : UInt64)
  | c (t : Mx) (u : Mx)
  deriving Inhabited
/-- Object slot 0 is recursive in `c`, a `String` in `d`. -/
inductive My where
  | e
  | c (t : My) (u : My)
  | d (s : String) (t : My)
  deriving Inhabited
inductive Ro where
  | lv (v : UInt64)
  | br (cs : List Ro) (w : UInt64)
  deriving Inhabited
structure P where
  xs : Array UInt64
  n : Nat
  deriving Inhabited
structure Q where
  ps : Array P
  tag : String
  l : List UInt64
  deriving Inhabited
def Tr.mk : Nat → UInt64 → Tr
  | 0, _ => .lf
  | d + 1, v => .nd (Tr.mk d (2 * v)) v (Tr.mk d (2 * v + 1))
def Tr.sh : Tr → String
  | .lf => \".\"
  | .nd l v r => s!\"({l.sh} {v} {r.sh})\"
def Tr.left : Tr → Tr
  | .nd l _ _ => l
  | .lf => .lf
def Tr.right : Tr → Tr
  | .nd _ _ r => r
  | .lf => .lf
def Mx.mk : Nat → UInt64 → Mx
  | 0, _ => .e
  | n + 1, v => match v % 3 with
    | 0 => .a v (Mx.mk n (v + 1))
    | 1 => .b (Mx.mk n (v + 2)) v
    | _ => .c (Mx.mk n (v + 1)) (Mx.mk (n / 2) (v + 5))
def My.mk : Nat → UInt64 → My
  | 0, _ => .e
  | n + 1, v => if v % 2 == 0 then .c (My.mk n (v + 1)) (My.mk (n / 2) (v + 3)) else .d s!\"s{v}\" (My.mk n (v + 3))
def My.sh : My → String
  | .e => \"e\"
  | .c t u => s!\"c({t.sh},{u.sh})\"
  | .d s t => s!\"d{s}({t.sh})\"
def My.slot0 : My → My
  | .c t _ => t
  | _ => .e
def My.slot1 : My → My
  | .c _ t => t
  | .d _ t => t
  | _ => .e
def Mx.sh : Mx → String
  | .e => \"e\"
  | .a x t => s!\"a{x}({t.sh})\"
  | .b t y => s!\"b({t.sh}){y}\"
  | .c t u => s!\"c({t.sh},{u.sh})\"
def Mx.slot0 : Mx → Mx
  | .a _ t => t
  | .b t _ => t
  | .c t _ => t
  | _ => .e
def Mx.slot1 : Mx → Mx
  | .c _ t => t
  | _ => .e
partial def Ro.sh : Ro → String
  | .lv v => toString v
  | .br cs w => s!\"[{\" \".intercalate (cs.map Ro.sh)}|{w}]\"
def Ro.shs (rs : List Ro) : String := \" \".intercalate (rs.map Ro.sh)
def Ro.kids : Ro → List Ro
  | .br cs _ => cs
  | .lv _ => []
def Ro.mk : Nat → UInt64 → Ro
  | 0, v => .lv v
  | d + 1, v => .br ((List.range (1 + v.toNat % 3)).map fun i => Ro.mk d (v + i.toUInt64)) v
def P.sh (p : P) : String := s!\"P{p.xs}/{p.n}\"
def Q.sh (q : Q) : String := s!\"Q{q.ps.toList.map P.sh}/{q.tag}/{q.l}\"
def mkL (n : Nat) (s : UInt64) : List UInt64 := (List.range n).map fun i => i.toUInt64 * 3 + s
def mkP (n : Nat) (s : UInt64) : P := { xs := ((List.range n).map (·.toUInt64 + s)).toArray, n := n }
def mkQ (n : Nat) (s : UInt64) : Q :=
  { ps := ((List.range n).map (fun i => mkP (i % 3 + 1) (s + i.toUInt64))).toArray, tag := s!\"t{s}\", l := mkL (n % 4) s }
@[noinline] def uIncL (l : unique (List UInt64)) (k : UInt64) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + k) :: uIncL xs k
@[noinline] def pIncL (l : List UInt64) (k : UInt64) : List UInt64 :=
  match l with
  | [] => []
  | x :: xs => (x + k) :: pIncL xs k
@[noinline] def uIncTr (t : unique Tr) (k : UInt64) : unique Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (uIncTr l k) (v + k) (uIncTr r k)
@[noinline] def pIncTr (t : Tr) (k : UInt64) : Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (pIncTr l k) (v + k) (pIncTr r k)
@[noinline] def uMirTr (t : unique Tr) : unique Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (uMirTr r) v (uMirTr l)
@[noinline] def pMirTr (t : Tr) : Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (pMirTr r) v (pMirTr l)
@[noinline] def uIncMx (m : unique Mx) (k : UInt64) : unique Mx :=
  match m with
  | .e => .e
  | .a x t => .a (x + k) (uIncMx t k)
  | .b t y => .b (uIncMx t k) (y + k)
  | .c t u => .c (uIncMx t k) (uIncMx u k)
@[noinline] def pIncMx (m : Mx) (k : UInt64) : Mx :=
  match m with
  | .e => .e
  | .a x t => .a (x + k) (pIncMx t k)
  | .b t y => .b (pIncMx t k) (y + k)
  | .c t u => .c (pIncMx t k) (pIncMx u k)
@[noinline] def pIncMy (m : My) (k : UInt64) : My :=
  match m with
  | .e => .e
  | .c t u => .c (pIncMy t k) (pIncMy u k)
  | .d s t => .d (s.push 'k') (pIncMy t k)
@[noinline] partial def pIncRo (r : Ro) (k : UInt64) : Ro :=
  match r with
  | .lv v => .lv (v + k)
  | .br cs w => .br (cs.map (pIncRo · k)) (w + k)
@[noinline] def uIncRo (r : unique Ro) (k : UInt64) : unique Ro :=
  match r with
  | .lv v => .lv (v + k)
  | .br cs w => .br (cs.map (pIncRo · k)) (w + k)
@[noinline] def uBumpPs (ps : unique (Array P)) (k : UInt64) : unique (Array P) :=
  ps.modify 0 (fun p => { p with xs := p.xs.push k })
@[noinline] def pBumpPs (ps : Array P) (k : UInt64) : Array P :=
  ps.modify 0 (fun p => { p with xs := p.xs.push k })
@[noinline] def pBumpP (p : P) (k : UInt64) : P := { p with xs := p.xs.push k, n := p.n + 1 }
@[noinline] def uPushA (a : unique (Array UInt64)) (k : UInt64) : unique (Array UInt64) := a.push k
@[noinline] def pPushA (a : Array UInt64) (k : UInt64) : Array UInt64 := a.push k
"

def aPreDecls : List String := ["uIncL", "pIncL", "uIncTr", "pIncTr", "uMirTr", "pMirTr", "uIncMx", "pIncMx", "pIncMy", "pIncRo", "uIncRo", "uBumpPs", "pBumpPs",
  "pBumpP", "uPushA", "pPushA", "Tr.left", "Tr.right", "Mx.slot0", "Mx.slot1", "My.slot0", "My.slot1", "Ro.kids"]

abbrev AEnv := List (String × AT)

structure AG where
  name : String
  ty : AT
  uniq : Bool
  deriving Inhabited

def aPickRead (env : AEnv) : G (Option (String × AT × String × (String → String))) := do
  let cands := env.filterMap fun (v, t) => if (aReads t).isEmpty then none else some (v, t)
  if cands.isEmpty then return none
  let (v, t) ← pick cands
  let (g, rt, f) ← pick (aReads t)
  return some (v, rt, g, f)

def aBody (gs : List AG) (c : String) (x : AT) (steps : Nat) : G String := do
  let mut env : AEnv := [("x", x)]
  let mut obs : List String := []
  let mut src := ""
  let mut n := 0
  for _ in [0:steps] do
    n := n + 1
    let v := s!"v{n}"
    match ← below 15 with
    | 0 | 1 | 2 =>
      if let some (w, rt, _, f) ← aPickRead env then
        src := src ++ s!"  let {v} : {rt.name} := {f w}\n"; env := env ++ [(v, rt)]
    | 3 =>
      if let some (w, rt, g, f) ← aPickRead env then
        let t := (env.lookup w).getD .l
        let same := (aReads t).filter (·.1 == g)
        let (_, _, f2) ← pick same
        src := src ++ s!"  let {v} : {rt.name} := {f w}\n  let {v}b : {rt.name} := {f2 w}\n"; env := env ++ [(v, rt), (s!"{v}b", rt)]
    | 4 | 5 | 6 =>
      let (w, t) ← pick env
      let ms := aMuts t c w "k"
      if !ms.isEmpty then
        let keep := (← below 2) == 0
        src := src ++ s!"  let {v} : {t.name} := {← pick ms}\n"; env := (if keep then env else env.filter (·.1 != w)) ++ [(v, t)]
    | 7 =>
      let (w, t) ← pick env
      src := src ++ s!"  let {v} := fun (_ : Unit) => {t.sh w}\n"; obs := obs ++ [s!"({v} ())"]
    | 8 =>
      let (w, t) ← pick env
      match ← below 3 with
      | 0 => src := src ++ s!"  let {v} : Array ({t.name}) := #[{w}, {w}]\n"; obs := obs ++ [s!"(toString ({v}.toList.map fun u => {t.sh "u"}))"]
      | 1 => src := src ++ s!"  let {v} : {t.name} × UInt64 := ({w}, k)\n"; obs := obs ++ [s!"{t.sh s!"{v}.1"}"]
      | _ => src := src ++ s!"  let {v} : List ({t.name}) := [{w}]\n"; obs := obs ++ [s!"(toString ({v}.map fun u => {t.sh "u"}))"]
    | 9 =>
      let (w, t) ← pick env
      src := src ++ s!"  let {v} : String := {t.sh w}\n"; obs := obs ++ [v]
    | 10 =>
      let (w, t) ← pick env
      let gt := gs.filter (·.ty == t)
      if !gt.isEmpty && (← below 2) == 0 then
        let g ← pick gt
        src := src ++ s!"  let {v} : {t.name} := {if g.uniq then c else ""}{g.name} {w} k\n"; env := env ++ [(v, t)]
      else
        let same := env.filter (·.2 == t)
        let (a, _) ← pick same
        if let some e := aJoin t a w then src := src ++ s!"  let {v} : {t.name} := {e}\n"; env := env ++ [(v, t)]
    | 12 | 13 =>
      let (w, t) := (env.find? (·.1 == "x")).getD (env.head!)
      let rs := aReads t
      let um := (aMuts t c w "k").filter (·.contains c)
      if !rs.isEmpty && !um.isEmpty then
        let (g, rt, f) ← pick rs
        src := src ++ s!"  let {v} : {rt.name} := {f w}\n"; env := env ++ [(v, rt)]
        match ← below 4 with
        | 0 =>
          let (_, _, f2) ← pick ((aReads t).filter (·.1 == g))
          src := src ++ s!"  let {v}b : {rt.name} := {f2 w}\n"; env := env ++ [(s!"{v}b", rt)]
        | 1 =>
          if let some (_, rt2, f2) := (aReads rt).head? then
            src := src ++ s!"  let {v}d : {rt2.name} := {f2 v}\n"; env := env ++ [(s!"{v}d", rt2)]
        | 2 =>
          if let some (_, rt2, f2) := (aReads rt).head? then
            let (_, _, f3) ← pick ((aReads t).filter (·.1 == g))
            src := src ++ s!"  let {v}d : {rt2.name} := {f2 v}\n  let {v}w : {rt.name} := {f3 w}\n"
            env := env ++ [(s!"{v}d", rt2), (s!"{v}w", rt)]
        | _ => pure ()
        src := src ++ s!"  let {v}u : {t.name} := {← pick um}\n"; env := env.filter (·.1 != w) ++ [(s!"{v}u", t)]
    | _ =>
      let (w, t) ← pick env
      let ms := aMuts t c "acc" "(k + i.toUInt64)"
      if !ms.isEmpty then
        let keep := (← below 2) == 0
        src := src ++ s!"  let {v} : {t.name} := Id.run do\n    let mut acc := {w}\n    for i in [0:(k % 3).toNat + 1] do\n      acc := {← pick ms}\n    return acc\n"
        env := (if keep then env else env.filter (·.1 != w)) ++ [(v, t)]
  let mut shown := obs
  for (w, t) in env do
    if (← below 3) != 0 || w == (env.getLast?.map (·.1)).getD "" then shown := shown ++ [t.sh w]
  let mut out := []
  while !shown.isEmpty do
    let i ← below shown.length
    out := out ++ [shown[i]!]; shown := shown.eraseIdx i
  return src ++ s!"  \" \".intercalate [{", ".intercalate out}]\n"

def genAliasParts (pre : String) : G (List String × String × String) := do
  let mut src := ""; let mut ds := []; let mut gs : List AG := []
  let ng ← below 3
  for i in [0:ng] do
    let name := s!"{pre}g{i}"; let t ← pick (aSubjects.filter (aJoin · "" "" |>.isSome))
    let u := (← below 2) == 0 && !t.isByValue
    let c := s!"/-c {name}-/"
    let ann := if u then s!"/-u {name}-/unique " else ""
    let rs := (aReads t).filter (·.2.1 == t)
    let r ← pick (aMuts t c "x" "k")
    let mut body := s!"  {r}\n"
    if let (some j, false) := (aJoin t "a" "y", rs.isEmpty) then
      let (_, _, f) ← pick rs
      body := s!"  let a : {t.name} := {f "x"}\n  let y : {t.name} := {r}\n  {j}\n"
    src := src ++ s!"@[noinline] def {name} (x : {ann}({t.name})) (k : UInt64) : {ann}({t.name}) :=\n{body}\n"
    ds := ds ++ [name]; gs := gs ++ [{ name, ty := t, uniq := u }]
  let nf := 2 + (← below 3)
  let mut fs : List (String × AT × Bool) := []
  for i in [0:nf] do
    let name := s!"{pre}f{i}"; let t ← pick aSubjects
    let u := (← below 2) == 0 && !t.isByValue
    let ann := if u then s!"/-u {name}-/unique " else ""
    let body ← aBody gs s!"/-c {name}-/" t (2 + (← below 6))
    src := src ++ s!"@[noinline] def {name} (x : {ann}({t.name})) (k : UInt64) : String :=\n{body}\n"
    ds := ds ++ [name]; fs := fs ++ [(name, t, u)]
  let mut mb := ""
  let calls := fs.map (fun (n, t, u) => (n, t, u, true)) ++ gs.map (fun g => (g.name, g.ty, g.uniq, false))
  for (name, t, u, isF) in calls do
    for j in [0:4] do
      let s := s!"({← below 1000} ^^^ z)"
      let b ← aBuild t s
      let k := s!"({← below 50} ^^^ z)"
      let res (e : String) := if isF then e else t.sh s!"({e})"
      let arg (e : String) := if u then s!"(/-m {name}-/copy {e})" else e
      if j % 2 == 0 then
        mb := mb ++ s!"  IO.println s!\"{name}: \{{res s!"{name} {arg b} {k}"}}\"\n"
      else
        mb := mb ++ s!"  let w{j} : {t.name} := {b}\n  IO.println s!\"{name}: \{{res s!"{name} {arg s!"w{j}"} {k}"}} \{{t.sh s!"w{j}"}}\"\n"
  return (ds, src, mb)

def genAliasBatch (seed count : Nat) : String := Id.run do
  let mut ds := aPreDecls; let mut src := ""; let mut runs := ""; let mut mainB := ""
  for s in [seed:seed+count] do
    let (d, c, b) := ((genAliasParts s!"s{s}").run false).run' (s.toUInt64 * 0x9E3779B97F4A7C15 + 7)
    ds := ds ++ d; src := src ++ c
    runs := runs ++ s!"def run{s} (z : UInt64) : IO Unit := do\n{b}\n"
    mainB := mainB ++ s!"  run{s} z\n  let a ← liveBlocks\n  run{s} z\n  let b ← liveBlocks\n  IO.println s!\"s{s} leak \{(b : Int) - a}\"\n"
  return s!"-- decls: {" ".intercalate ds}\n{aPrelude}{src}{runs}def main (args : List String) : IO Unit := do\n  let z := args.length.toUInt64\n{mainB}"

def main (args : List String) : IO Unit := do
  if args.head! == "split" then
    IO.print (genSplit ((args.drop 3).contains "stress") (args[1]!.toNat!) (args[2]!.toNat!)); return
  if args.head! == "batch" && (args.drop 3).contains "alias" then
    IO.print (genAliasBatch (args[1]!.toNat!) (args[2]!.toNat!)); return
  if args.head! == "batch" then
    IO.print (genBatch ((args.drop 3).contains "stress") (args[1]!.toNat!) (args[2]!.toNat!) ((args.drop 3).contains "annot")); return
  if args.head! == "annot-break" then IO.print (genAnnotBreak args[1]!.toNat!.toUInt64); return
  if args.tail!.contains "alias" then IO.print (genAliasBatch args.head!.toNat! 1); return
  if args.tail!.contains "annot" then IO.print (genBatch false args.head!.toNat! 1 true); return
  let seed := (args.head!.toNat!).toUInt64
  IO.print ((genProgram.run (args.tail!.contains "stress")).run' (seed * 0x9E3779B97F4A7C15 + 1))
