module

public import Lean.Data.Name
public import Hpl.Front.Prim
public import Std.Data.HashSet.Basic
public import Gear.WfLemmas
import Gear.Graph
public import Gear.Codec
public import Gear.Layout
import Gear.Codec.Derive
import Hpl.Front.CatchAll
open Gear

public section

namespace Hpl

@[exhaustive] inductive Slot.Of (α : Type) where
  | obj (i : Nat)
  | usize (i : Nat)
  | scalar (words off : Nat) (ty : α)
  deriving Inhabited

def Slot.Of.sameAt {α β : Type} : Slot.Of α → Slot.Of β → Bool
  | .obj i, .obj j | .usize i, .usize j => i == j
  | .scalar w o _, .scalar w' o' _ => w == w' && o == o'
  | .obj _, _ | .usize _, _ | .scalar .., _ => false

def Slot.Of.atHash {α : Type} : Slot.Of α → UInt64
  | .obj i => mixHash 0 (hash i)
  | .usize i => mixHash 1 (hash i)
  | .scalar w o _ => mixHash (mixHash 2 (hash w)) (hash o)

inductive Ty.Bound where
  | bits (n : Nat)
  | word
  deriving DecidableEq, Repr, Inhabited, Hashable

def Ty.Bound.text : Ty.Bound → String
  | .bits n => toString n
  | .word => "word"

inductive Ty.Lean where
  | app (head : Lean.Name) (levels : List Nat) (args : List Ty.Lean)
  | nat (n : Nat)
  | arrow (dom cod : Ty.Lean)
  | mdata (data : String) (t : Ty.Lean)
  | other (text : String)
  | sized (n : Nat) (t : Ty.Lean)
  | bounded (bound : Ty.Bound) (t : Ty.Lean)
  | var (i : Nat)
with
  @[computed_field] hash : Ty.Lean → UInt64
    | .app h us as => as.attach.foldl (fun r ⟨a, _⟩ => mixHash r a.hash) (mixHash (mixHash 0 (Hashable.hash h)) (Hashable.hash us))
    | .nat n => mixHash 1 (Hashable.hash n)
    | .arrow d c => mixHash (mixHash 2 d.hash) c.hash
    | .mdata s t => mixHash (mixHash 3 (Hashable.hash s)) t.hash
    | .other s => mixHash 4 (Hashable.hash s)
    | .sized n t => mixHash (mixHash 5 (Hashable.hash n)) t.hash
    | .bounded b t => mixHash (mixHash 6 (Hashable.hash b)) t.hash
    | .var i => mixHash 8 (Hashable.hash i)
  @[computed_field] openVar : Ty.Lean → Bool
    | .var _ => true
    | .app _ _ as => as.attach.any fun ⟨a, _⟩ => a.openVar
    | .arrow a b => a.openVar || b.openVar
    | .mdata _ t => t.openVar
    | .sized _ t => t.openVar
    | .bounded _ t => t.openVar
    | .nat _ => false
    | .other _ => false
  @[computed_field] anyHead : Ty.Lean → Bool
    | .app h _ as => h == ``lcAny || as.attach.any fun ⟨a, _⟩ => a.anyHead
    | .arrow d c => d.anyHead || c.anyHead
    | .mdata _ t => t.anyHead
    | .sized _ t => t.anyHead
    | .bounded _ t => t.anyHead
    | .nat _ => false
    | .other _ => false
    | .var _ => false
  deriving Inhabited

mutual
def Ty.Lean.beq : Ty.Lean → Ty.Lean → Bool
  | .app h us as, .app h' us' bs => h == h' && us == us' && Ty.Lean.beqs as bs
  | .nat a, .nat b => a == b
  | .arrow d c, .arrow d' c' => Ty.Lean.beq d d' && Ty.Lean.beq c c'
  | .mdata a t, .mdata b u => a == b && Ty.Lean.beq t u
  | .other a, .other b => a == b
  | .sized n t, .sized m u => n == m && Ty.Lean.beq t u
  | .bounded n t, .bounded m u => n == m && Ty.Lean.beq t u
  | .var i, .var j => i == j
  | .app .., _ | .nat _, _ | .arrow .., _ | .mdata .., _ | .other _, _ | .sized .., _ | .bounded .., _ | .var _, _ => false
def Ty.Lean.beqs : List Ty.Lean → List Ty.Lean → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.Lean.beq a b && Ty.Lean.beqs as bs
  | [], _ :: _ | _ :: _, [] => false
end

mutual
theorem Ty.Lean.beq_eq : ∀ a b : Ty.Lean, Ty.Lean.beq a b = true ↔ a = b
  | .app h us as, b => by cases b <;> simp [Ty.Lean.beq, Ty.Lean.beqs_eq as, and_assoc]
  | .nat n, b => by cases b <;> simp [Ty.Lean.beq]
  | .arrow d c, b => by cases b <;> simp [Ty.Lean.beq, Ty.Lean.beq_eq d, Ty.Lean.beq_eq c]
  | .mdata a t, b => by cases b <;> simp [Ty.Lean.beq, Ty.Lean.beq_eq t]
  | .other a, b => by cases b <;> simp [Ty.Lean.beq]
  | .sized n t, b => by cases b <;> simp [Ty.Lean.beq, Ty.Lean.beq_eq t]
  | .bounded n t, b => by cases b <;> simp [Ty.Lean.beq, Ty.Lean.beq_eq t]
  | .var i, b => by cases b <;> simp [Ty.Lean.beq]
theorem Ty.Lean.beqs_eq : ∀ as bs : List Ty.Lean, Ty.Lean.beqs as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Ty.Lean.beqs]
  | a :: as, bs => by cases bs <;> simp [Ty.Lean.beqs, Ty.Lean.beq_eq a, Ty.Lean.beqs_eq as]
end

def Ty.Lean.beqS (a b : Ty.Lean) : Bool :=
  withPtrEq a b (fun _ => a.hash == b.hash && Ty.Lean.beq a b) (fun h => by subst h; simpa using (Ty.Lean.beq_eq a a).2 rfl)

instance : BEq Ty.Lean := ⟨Ty.Lean.beqS⟩

theorem Ty.Lean.beqS_iff (a b : Ty.Lean) : Ty.Lean.beqS a b = true ↔ a = b := by
  unfold Ty.Lean.beqS withPtrEq
  constructor
  · intro h; simp at h; exact (Ty.Lean.beq_eq _ _).1 h.2
  · intro h; subst h; simp; exact (Ty.Lean.beq_eq _ _).2 rfl

instance : LawfulBEq Ty.Lean where
  eq_of_beq h := (Ty.Lean.beqS_iff _ _).1 h
  rfl := (Ty.Lean.beqS_iff _ _).2 rfl

def Ty.Lean.headText (h : Lean.Name) (us : List Nat) : String :=
  h.toString (escape := false) ++ if us.isEmpty then "" else ".{" ++ ", ".intercalate (us.map toString) ++ "}"

mutual
def Ty.Lean.textTo (atom : Bool) (acc : String) : Ty.Lean → String
  | .app h us [] => acc ++ Ty.Lean.headText h us
  | .app h us (a :: as) =>
    let acc := (if atom then acc.push '(' else acc) ++ Ty.Lean.headText h us
    let acc := Ty.Lean.textsTo (a :: as) acc
    if atom then acc.push ')' else acc
  | .nat n => acc ++ toString n
  | .arrow d c =>
    let acc := Ty.Lean.textTo true (if atom then acc.push '(' else acc) d ++ " -> "
    let acc := Ty.Lean.textTo (!(c matches .arrow ..)) acc c
    if atom then acc.push ')' else acc
  | .mdata d t =>
    let acc := Ty.Lean.textTo false ((if atom then acc.push '(' else acc) ++ "[mdata " ++ d ++ " ") t ++ "]"
    if atom then acc.push ')' else acc
  | .other s => acc ++ s
  | .sized n t => Ty.Lean.textTo true (acc ++ s!"~A{n}:") t
  | .bounded b t => Ty.Lean.textTo true (acc ++ s!"~B{b.text}:") t
  | .var i => acc ++ s!"#{i}"
def Ty.Lean.textsTo : List Ty.Lean → String → String
  | [], acc => acc
  | a :: as, acc => Ty.Lean.textsTo as (Ty.Lean.textTo true (acc.push ' ') a)
end

def Ty.Lean.text (atom : Bool) (t : Ty.Lean) : String := Ty.Lean.textTo atom "" t

def Ty.Lean.render (t : Ty.Lean) : String := t.text false

instance : Hashable Ty.Lean := ⟨Ty.Lean.hash⟩

instance : ToString Ty.Lean := ⟨Ty.Lean.render⟩

instance : Repr Ty.Lean := ⟨fun t p => reprPrec t.render p⟩

def Ty.productHead : Lean.Name := `Hpl.Internal.Prod

def Ty.productCtor : Lean.Name := `Hpl.Internal.Prod.mk

def Ty.isProduct (c : Lean.Name) : Bool := c == ``Prod || c == ``MProd || c == ``PProd || c == Ty.productHead

def Ty.Lean.prod : Ty.Lean → Bool
  | .app h [] (_ :: _) => Ty.isProduct h
  | .app _ _ _ | .nat _ | .arrow .. | .mdata .. | .other _ | .sized .. | .bounded .. | .var _ => false

def Ty.Lean.const (n : Lean.Name) : Ty.Lean := .app n [] []

def Ty.Lean.natTy : Ty.Lean := .const ``Nat
def Ty.Lean.usizeTy : Ty.Lean := .const ``USize
def Ty.Lean.boolTy : Ty.Lean := .const ``Bool
def Ty.Lean.u8Ty : Ty.Lean := .const ``UInt8
def Ty.Lean.u32Ty : Ty.Lean := .const ``UInt32
def Ty.Lean.u64Ty : Ty.Lean := .const ``UInt64
def Ty.Lean.erasedTy : Ty.Lean := .const ``lcErased
def Ty.Lean.lbFrameTy : Ty.Lean := .const `Hpl.Internal.LbFrame
def Ty.Lean.u128Ty : Ty.Lean := .const `Hpl.Internal.UInt128
def Ty.Lean.anyTy : Ty.Lean := .const ``lcAny
def Ty.Lean.listOf (e : Ty.Lean) : Ty.Lean := .app ``List [] [e]

def Ty.Lean.compatibleLevels (us vs : List Nat) (infer : Bool) : Bool :=
  us == vs || (infer && (us.isEmpty || vs.isEmpty))

mutual
def Ty.Lean.mergeEvidence? (a b : Ty.Lean) : Option Ty.Lean := do
  if a == b || b == .anyTy then return a
  if a == .anyTy || a == .erasedTy then return b
  if b == .erasedTy then return a
  match a, b with
  | .app f us ps, .app g vs ts =>
    guard (f == g && Ty.Lean.compatibleLevels us vs true)
    return .app f (if us.isEmpty then vs else us) (← Ty.Lean.mergeEvidenceList? ps ts)
  | .arrow p q, .arrow t u => return .arrow (← Ty.Lean.mergeEvidence? p t) (← Ty.Lean.mergeEvidence? q u)
  | .mdata x p, .mdata y t => guard (x == y); return .mdata x (← Ty.Lean.mergeEvidence? p t)
  | .sized n p, .sized m t => guard (n == m); return .sized n (← Ty.Lean.mergeEvidence? p t)
  | .bounded n p, .bounded m t => guard (n == m); return .bounded n (← Ty.Lean.mergeEvidence? p t)
  | _, _ => none
def Ty.Lean.mergeEvidenceList? : List Ty.Lean → List Ty.Lean → Option (List Ty.Lean)
  | [], [] => some []
  | p :: ps, t :: ts => do return (← Ty.Lean.mergeEvidence? p t) :: (← Ty.Lean.mergeEvidenceList? ps ts)
  | _, _ => none
end

mutual
def Ty.Lean.inst (σ : List Ty.Lean) : Ty.Lean → Ty.Lean
  | .app h us as => .app h us (Ty.Lean.insts σ as)
  | .arrow d c => .arrow (Ty.Lean.inst σ d) (Ty.Lean.inst σ c)
  | .mdata s t => .mdata s (Ty.Lean.inst σ t)
  | .sized n t => .sized n (Ty.Lean.inst σ t)
  | .bounded b t => .bounded b (Ty.Lean.inst σ t)
  | .var i => σ.getD i (.var i)
  | t@(.nat _) | t@(.other _) => t
def Ty.Lean.insts (σ : List Ty.Lean) : List Ty.Lean → List Ty.Lean
  | [] => []
  | t :: ts => Ty.Lean.inst σ t :: Ty.Lean.insts σ ts
end

def Ty.Lean.spine? : Ty.Lean → Option (Lean.Name × List Ty.Lean)
  | .app h _ as => some (h, as)
  | .mdata _ t => Ty.Lean.spine? t
  | .nat _ | .arrow .. | .other _ | .sized .. | .bounded .. | .var _ => none

def Ty.Lean.arg? (i : Nat) (k : Ty.Lean) : Option Ty.Lean := (k.spine?).bind (·.2[i]?)

def Ty.Lean.elem? : Ty.Lean → Option Ty.Lean
  | .app h _ [e] => if h == ``Array then some e else none
  | .app h _ [] => if h == ``ByteArray then some .u8Ty else if h == ``FloatArray then some (.const ``Float) else none
  | .mdata _ t | .sized _ t => Ty.Lean.elem? t
  | .app _ _ (_ :: _ :: _) | .nat _ | .arrow .. | .other _ | .bounded .. | .var _ => none

def Ty.Lean.arrows (params : List Ty.Lean) (ret : Ty.Lean) : Ty.Lean := params.foldr .arrow ret

def Ty.Lean.product : List Ty.Lean → Ty.Lean
  | [] => .const ``PUnit
  | [a] => a
  | ts => .app Ty.productHead [] ts

inductive Ty.Key where
  | lean (t : Ty.Lean)
  | tuple (k : Ty.Key)
  | cell (k : Ty.Key)
  | fixed (n : Nat) (elem : Ty.Key)
  | lb
with
  @[computed_field] hash : Ty.Key → UInt64
    | .lean t => mixHash 1 t.hash
    | .tuple k => mixHash 2 k.hash
    | .cell k => mixHash 3 k.hash
    | .fixed n e => mixHash (mixHash 5 (Hashable.hash n)) e.hash
    | .lb => 6
  @[computed_field] text : Ty.Key → Thunk String
    | .lean t => Thunk.mk fun _ => t.render
    | .tuple k => Thunk.mk fun _ => "~T:" ++ k.text.get
    | .cell k => Thunk.mk fun _ => "~cell:" ++ k.text.get
    | .fixed n e => Thunk.mk fun _ => s!"~A{n}:{e.text.get}"
    | .lb => Thunk.mk fun _ => "_hpl_lb"
  @[computed_field] nameHash : Ty.Key → Thunk UInt64
    | .lean t => Thunk.mk fun _ => Hashable.hash t.render
    | .tuple k => Thunk.mk fun _ => Hashable.hash ("~T:" ++ k.text.get)
    | .cell k => Thunk.mk fun _ => Hashable.hash ("~cell:" ++ k.text.get)
    | .fixed n e => Thunk.mk fun _ => Hashable.hash s!"~A{n}:{e.text.get}"
    | .lb => Thunk.mk fun _ => Hashable.hash "_hpl_lb"
  deriving Inhabited

def Ty.Key.beq : Ty.Key → Ty.Key → Bool
  | .lean a, .lean b => a == b
  | .tuple a, .tuple b | .cell a, .cell b => Ty.Key.beq a b
  | .fixed n a, .fixed m b => n == m && Ty.Key.beq a b
  | .lb, .lb => true
  | .lean _, _ | .tuple _, _ | .cell _, _ | .fixed .., _ | .lb, _ => false



theorem Ty.Key.beq_eq : ∀ a b : Ty.Key, Ty.Key.beq a b = true ↔ a = b
  | .lean a, b => by cases b <;> simp [Ty.Key.beq]
  | .tuple a, b => by cases b <;> simp [Ty.Key.beq, Ty.Key.beq_eq a]
  | .cell a, b => by cases b <;> simp [Ty.Key.beq, Ty.Key.beq_eq a]
  | .fixed n a, b => by cases b <;> simp [Ty.Key.beq, Ty.Key.beq_eq a]
  | .lb, b => by cases b <;> simp [Ty.Key.beq]

def Ty.Key.beqS (a b : Ty.Key) : Bool :=
  withPtrEq a b (fun _ => a.hash == b.hash && Ty.Key.beq a b) (fun h => by subst h; simpa using (Ty.Key.beq_eq a a).2 rfl)

instance : BEq Ty.Key := ⟨Ty.Key.beqS⟩

theorem Ty.Key.beqS_iff (a b : Ty.Key) : Ty.Key.beqS a b = true ↔ a = b := by
  unfold Ty.Key.beqS withPtrEq
  constructor
  · intro h; simp at h; exact (Ty.Key.beq_eq _ _).1 h.2
  · intro h; subst h; simp; exact (Ty.Key.beq_eq _ _).2 rfl

instance : LawfulBEq Ty.Key where
  eq_of_beq h := (Ty.Key.beqS_iff _ _).1 h
  rfl := (Ty.Key.beqS_iff _ _).2 rfl

def Ty.Key.render (k : Ty.Key) : String := k.text.get

instance : Hashable Ty.Key := ⟨Ty.Key.hash⟩

instance : ToString Ty.Key := ⟨Ty.Key.render⟩

instance : Repr Ty.Key := ⟨fun k p => reprPrec k.render p⟩

def Ty.Key.head : Ty.Key → Ty.Key
  | .lean (.app h us _) => .lean (.app h us [])
  | .lean t => .lean t
  | .tuple k => .tuple k.head
  | .cell k => .cell k.head
  | .fixed n e => .fixed n e.head
  | .lb => .lb

def Ty.Key.leanType? : Ty.Key → Option Ty.Lean
  | .lean t => some t
  | .tuple _ | .cell _ | .fixed .. | .lb => none

def Ty.Key.prod : Ty.Key → Bool
  | .lean t => t.prod
  | .tuple _ | .cell _ | .fixed .. | .lb => false

def Ty.Key.untuple : Ty.Key → Ty.Key
  | .tuple k => k
  | k@(.lean _) | k@(.cell _) | k@(.fixed ..) | k@.lb => k

inductive LeanForm where
  | ctor (cidx : Nat)
  | array
  deriving BEq, Hashable, Repr, Inhabited

structure CAbi where
  name : Lean.Name
  members : List (String × Bool)
  deriving BEq, Hashable, Repr, Inhabited

inductive Order where
  | lean
  | hpl
  | c (abi : Option CAbi)
  deriving BEq, Hashable, Repr, Inhabited

structure Rec.Plc where
  private mk ::
  order : Order
  planar : Bool

instance : BEq Rec.Plc := ⟨fun a b => a.order == b.order && a.planar == b.planar⟩

instance : Hashable Rec.Plc := ⟨fun a => mixHash (hash a.order) (hash a.planar)⟩

instance : Repr Rec.Plc := ⟨fun a _ => "{ order := " ++ repr a.order ++ ", planar := " ++ repr a.planar ++ " }"⟩

namespace Codec
derive_codec Hpl.LeanForm Hpl.CAbi Hpl.Order
end Codec

def Rec.Plc.codecGet (n : Nat) : Codec.Dec Rec.Plc := do
  let o ← Codec.Codec.get n
  let p ← Codec.Codec.get n
  pure ⟨o, p⟩

instance : Codec.Codec Rec.Plc := ⟨fun a => Codec.seq (Codec.Codec.put a.order) (Codec.Codec.put a.planar), Rec.Plc.codecGet⟩

structure Rec.Of (α : Type) where
  lean : LeanForm
  fields : List (Slot.Of α × α)
  plc : Rec.Plc
  params : List Nat := []

def Rec.Of.order {α : Type} (r : Rec.Of α) : Order := r.plc.order

def Rec.Of.planar {α : Type} (r : Rec.Of α) : Bool := r.plc.planar

def LeanForm.cidx : LeanForm → Nat
  | .ctor c => c
  | .array => 0

def Rec.Of.cidx {α : Type} (r : Rec.Of α) : Nat := r.lean.cidx

theorem Rec.Of.sizeOf_snd_lt {α : Type} [SizeOf α] {r : Rec.Of α} {p : Slot.Of α × α} (h : p ∈ r.fields) : sizeOf p.2 < sizeOf r := by
  have := sizeOf_snd_lt_of_mem h; rcases r with ⟨l, fs, o, ps⟩; simp_all; omega

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Rec.Of.sizeOf_snd_lt ‹_ ∈ Rec.Of.fields _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

@[exhaustive] inductive Ty where
  | bool | u8 | u16 | u32 | u64 | usize | f64 | f32 | obj
  | int
  | struct (key : Ty.Key) (r : Rec.Of Ty)
  | arr (elem : Ty)
  | adt (key : Ty.Key)
  | sum (key : Ty.Key)
  | u128
with
  @[computed_field] hash : Ty → UInt64
    | .bool => 0 | .u8 => 1 | .u16 => 2 | .u32 => 3 | .u64 => 4 | .usize => 5 | .f64 => 6 | .f32 => 7 | .obj => 8 | .int => 9
    | .struct n r => r.fields.attach.foldl (fun h ⟨(l, t), _⟩ => mixHash h (mixHash l.atHash t.hash))
        (mixHash (mixHash 10 n.hash) (Hashable.hash r.cidx))
    | .arr e => mixHash 11 e.hash
    | .adt n => mixHash 12 n.hash
    | .sum n => mixHash 13 n.hash
    | .u128 => 14
  deriving Inhabited

abbrev Slot := Slot.Of Ty

def Ty.Bound.lay? : Ty.Bound → Option Ty
  | .bits 8 => some .u8
  | .bits 16 => some .u16
  | .bits 32 => some .u32
  | .bits 64 => some .u64
  | .word => some .usize
  | .bits _ => none

def Ty.bound? : Ty → Option Ty.Bound
  | .u8 => some (.bits 8)
  | .u16 => some (.bits 16)
  | .u32 => some (.bits 32)
  | .u64 => some (.bits 64)
  | .usize => some .word
  | .bool | .f64 | .f32 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => none

abbrev Rec := Rec.Of Ty

def Ty.offsets (ls : List (Nat × Nat)) : List Nat × Nat × Nat := Gear.Layout.pack (ls.map Gear.Layout.Field.scalar)

def Ty.cStruct (ls : List (Nat × Nat)) : Nat × Nat :=
  let p := Gear.Layout.place .declared (ls.map Gear.Layout.Field.scalar)
  (p.size, p.align)

def Ty.u128On (d : Gear.Layout.Data) : Nat × Nat := if d.wide then d.prim 16 else Ty.cStruct [d.prim 8, d.prim 8]

def Ty.fieldClass : Ty → Gear.Layout.Class
  | .obj | .int | .arr _ | .adt _ => .ptr
  | .usize => .word
  | .bool | .u8 | .u16 | .u32 | .u64 | .f64 | .f32 | .u128 | .struct .. | .sum _ => .scalar

def Rec.Of.members (r : Rec) (ls : List (Nat × Nat)) : Gear.Layout.Order × List Gear.Layout.Field :=
  (if r.order == .hpl then .byClassThenAlignDesc else .declared,
   (r.fields.zip ls).map fun ((_, t), sa) => { cls := t.fieldClass, size := sa.1, align := sa.2 })

def Ty.layoutWith (d : Gear.Layout.Data) (sum : Ty.Key → Option (Nat × Nat)) : Ty → Option (Nat × Nat)
  | .bool | .u8 => some (d.prim 1) | .u16 => some (d.prim 2) | .u32 | .f32 => some (d.prim 4) | .u64 | .f64 => some (d.prim 8)
  | .u128 => some (Ty.u128On d)
  | .usize => some (d.word, d.word)
  | .obj | .int | .arr _ | .adt _ => some (d.ptr, d.ptr)
  | .sum n => sum n
  | .struct _ r => do
    let ls ← r.fields.attach.mapM fun ⟨f, _⟩ => f.2.layoutWith d sum
    let (o, ms) := r.members ls
    let p := Gear.Layout.place o ms
    pure (p.size, p.align)
decreasing_by
  have h := List.sizeOf_lt_of_mem ‹f ∈ r.fields›
  rcases r with ⟨l, fs, o, ps⟩
  rcases f with ⟨s, t⟩
  simp_all
  omega

def Ty.cellField (d : Gear.Layout.Data) (t : Ty) : Gear.Layout.Field :=
  match t.fieldClass, t.layoutWith d fun _ => none with
  | .scalar, some sa => .scalar sa
  | .word, _ => .word d
  | .ptr, _ | .scalar, none => .ptr d

structure Hdr where
  objs : Nat
  usize : Nat
  ssize : Nat
  deriving BEq, Hashable, Repr, Inhabited

def Rec.Of.leanHdr (r : Rec) : Hdr :=
  match r.lean with
  | .array => ⟨0, 0, 0⟩
  | .ctor _ => r.fields.foldl (fun h q => match q.1 with
    | .obj _ => { h with objs := h.objs + 1 }
    | .usize _ => { h with usize := h.usize + 1 }
    | .scalar .. => { h with ssize := h.ssize + (Ty.cellField .lp64 q.2).size }) ⟨0, 0, 0⟩

mutual
def Check.tyEq : Ty → Ty → Bool
  | a@(.struct n r), b@(.struct n' r') =>
    a.hash == b.hash && n == n' && r.cidx == r'.cidx && r.leanHdr == r'.leanHdr && Check.fieldsEq r.fields r'.fields
  | .arr a, .arr b => Check.tyEq a b
  | .adt a, .adt b | .sum a, .sum b => a == b
  | .bool, .bool | .u8, .u8 | .u16, .u16 | .u32, .u32 | .u64, .u64 | .usize, .usize | .f64, .f64 | .f32, .f32 | .obj, .obj
  | .int, .int | .u128, .u128 => true
  | .bool .., _ | .u8 .., _ | .u16 .., _ | .u32 .., _ | .u64 .., _ | .usize .., _ | .f64 .., _ | .f32 .., _ | .obj .., _ | .int .., _ | .struct .., _ | .arr .., _ | .adt .., _ | .sum .., _ | .u128 .., _ => false
def Check.fieldsEq : List (Slot.Of Ty × Ty) → List (Slot.Of Ty × Ty) → Bool
  | [], [] => true
  | (l, t) :: fs, (l', t') :: fs' => l.sameAt l' && Check.tyEq t t' && Check.fieldsEq fs fs'
  | _, _ => false
end

instance : BEq Ty := ⟨Check.tyEq⟩

def reprCtor (name : String) (args : List Std.Format) (p : Nat) : Std.Format :=
  Repr.addAppParen (.group (.nest (if p ≥ max_prec then 1 else 2) (args.foldl (fun f a => f ++ .line ++ a) (.text name)))) p

def reprList : List Std.Format → Std.Format
  | [] => "[]"
  | fs => .bracket "[" (.joinSep fs ("," ++ .line)) "]"

def reprPair (a b : Std.Format) : Std.Format := .bracket "(" (.joinSep [a, b] ("," ++ .line)) ")"

def reprFields (fs : List (String × Std.Format)) : Std.Format :=
  .bracket "{ " (.joinSep (fs.map fun (n, f) => n ++ " := " ++ Std.Format.group (.nest (n.length + 4) f)) ("," ++ .line)) " }"

def Slot.Of.reprLoc {α : Type} : Slot.Of α → Std.Format
  | .obj i => reprCtor "Hpl.Loc.obj" [reprArg i] 0
  | .usize i => reprCtor "Hpl.Loc.usize" [reprArg i] 0
  | .scalar w o _ => reprCtor "Hpl.Loc.scalar" [reprArg w, reprArg o] 0

mutual
def Ty.reprAt : Ty → Nat → Std.Format
  | .bool, p => reprCtor "Hpl.Ty.bool" [] p
  | .u8, p => reprCtor "Hpl.Ty.u8" [] p
  | .u16, p => reprCtor "Hpl.Ty.u16" [] p
  | .u32, p => reprCtor "Hpl.Ty.u32" [] p
  | .u64, p => reprCtor "Hpl.Ty.u64" [] p
  | .usize, p => reprCtor "Hpl.Ty.usize" [] p
  | .f64, p => reprCtor "Hpl.Ty.f64" [] p
  | .f32, p => reprCtor "Hpl.Ty.f32" [] p
  | .obj, p => reprCtor "Hpl.Ty.obj" [] p
  | .int, p => reprCtor "Hpl.Ty.int" [] p
  | .struct n r, p =>
    let h := r.leanHdr
    reprCtor "Hpl.Ty.struct" [reprArg n.render, reprArg r.cidx, reprArg h.objs, reprArg h.usize, reprArg h.ssize, reprList (Ty.reprFields r.fields)] p
  | .arr e, p => reprCtor "Hpl.Ty.arr" [Ty.reprAt e max_prec] p
  | .adt n, p => reprCtor "Hpl.Ty.adt" [reprArg n.render] p
  | .sum n, p => reprCtor "Hpl.Ty.sum" [reprArg n.render] p
  | .u128, p => reprCtor "Hpl.Ty.u128" [] p
def Ty.reprSlot : Slot.Of Ty → Nat → Std.Format
  | .obj i, p => reprCtor "Hpl.Slot.obj" [reprArg i] p
  | .usize i, p => reprCtor "Hpl.Slot.usize" [reprArg i] p
  | .scalar w o t, p => reprCtor "Hpl.Slot.scalar" [reprArg w, reprArg o, Ty.reprAt t max_prec] p
def Ty.reprFields : List (Slot.Of Ty × Ty) → List Std.Format
  | [] => []
  | (l, t) :: fs => reprPair l.reprLoc (Ty.reprAt t 0) :: Ty.reprFields fs
end

instance : Repr Ty := ⟨Ty.reprAt⟩

mutual
def Ty.hashOf : Ty → UInt64
  | .bool => 0 | .u8 => 1 | .u16 => 2 | .u32 => 3 | .u64 => 4 | .usize => 5 | .f64 => 6 | .f32 => 7 | .obj => 8 | .int => 9
  | .struct n r =>
    let h := r.leanHdr
    mixHash (mixHash (mixHash (mixHash (mixHash (mixHash 10 n.nameHash.get) (Hashable.hash r.cidx)) (Hashable.hash h.objs)) (Hashable.hash h.usize)) (Hashable.hash h.ssize)) (Ty.hashFields 7 r.fields)
  | .arr e => mixHash 11 (Ty.hashOf e)
  | .adt n => mixHash 12 n.nameHash.get
  | .sum n => mixHash 13 n.nameHash.get
  | .u128 => 14
def Ty.hashFields (r : UInt64) : List (Slot.Of Ty × Ty) → UInt64
  | [] => r
  | (l, t) :: fs => Ty.hashFields (mixHash r (mixHash l.atHash (Ty.hashOf t))) fs
end

instance : Hashable Ty := ⟨Ty.hash⟩

def Ty.show : Ty → String
  | .bool => "Bool" | .u8 => "UInt8" | .u16 => "UInt16" | .u32 => "UInt32" | .u64 => "UInt64"
  | .usize => "USize" | .f64 => "Float" | .f32 => "Float32" | .obj => "object" | .int => "Int" | .u128 => "UInt128"
  | .struct n .. => n.render
  | .arr e => s!"Array ({e.show})"
  | .adt n | .sum n => n.render

def Ty.bytesOn (wordBytes : Nat) : Ty → Nat
  | .bool | .u8 => 1 | .u16 => 2 | .u32 | .f32 => 4 | .u64 | .f64 => 8
  | .usize | .obj | .int | .arr _ | .adt _ => wordBytes
  | .struct .. | .sum _ | .u128 => 8

def Ty.bytes (t : Ty) : Nat := t.bytesOn 8

def Ty.maxOn (word : Nat) (t : Ty) : Nat := 2 ^ (8 * t.bytesOn (word / 8)) - 1

def Ty.wrapOn (word : Nat) (t : Ty) (n : Nat) : Nat := n % (t.maxOn word + 1)

def Narrow.smallMaxOn (bits : Nat) : Nat := 2 ^ (bits - 1) - 1

def Ty.tupOnly : Ty → Bool
  | .struct (.tuple _) .. => true
  | _ => false

abbrev Var := Nat
abbrev JoinId := Nat

@[exhaustive] inductive SVal where
  | scalar (n : Nat)
  | ctor (cidx : Nat) (fs : List SVal)
  | clo (fn : Lean.Name) (sym : String) (arity : Nat) (fixed : List SVal)
  | str (s : String)
  deriving Inhabited

mutual
def SVal.reprAt : SVal → Nat → Std.Format
  | .scalar n, p => reprCtor "Hpl.SVal.scalar" [reprArg n] p
  | .ctor c fs, p => reprCtor "Hpl.SVal.ctor" [reprArg c, reprList (SVal.reprAll fs)] p
  | .clo f s n fs, p => reprCtor "Hpl.SVal.clo" [reprArg f, reprArg s, reprArg n, reprList (SVal.reprAll fs)] p
  | .str s, p => reprCtor "Hpl.SVal.str" [reprArg s] p
def SVal.reprAll : List SVal → List Std.Format
  | [] => []
  | v :: vs => SVal.reprAt v 0 :: SVal.reprAll vs
end

instance : Repr SVal := ⟨SVal.reprAt⟩

mutual
def SVal.beq : SVal → SVal → Bool
  | .scalar a, .scalar b => a == b
  | .ctor a fs, .ctor b gs => a == b && SVal.beqAll fs gs
  | .clo f s n fs, .clo g t m gs => f == g && (s == t && (n == m && SVal.beqAll fs gs))
  | .str a, .str b => a == b
  | .scalar .., _ | .ctor .., _ | .clo .., _ | .str .., _ => false
def SVal.beqAll : List SVal → List SVal → Bool
  | [], [] => true
  | a :: as, b :: bs => SVal.beq a b && SVal.beqAll as bs
  | _, _ => false
end

instance : BEq SVal := ⟨SVal.beq⟩

def SVal.clos : SVal → List (Lean.Name × String × Nat)
  | .scalar _ | .str _ => []
  | .clo f s n fs => (f, s, n) :: fs.attach.flatMap fun ⟨f, _⟩ => f.clos
  | .ctor _ fs => fs.attach.flatMap fun ⟨f, _⟩ => f.clos

@[exhaustive] inductive Lit where
  | bool (b : Bool)
  | int (ty : Ty) (n : Nat)
  | f64 (bits : UInt64)
  | f32 (bits : UInt32)
  | nat (n : Nat)
  | erased
  | str (s : String)
  | boxed (ty : Ty) (bits : UInt64)
  | static (s : SVal)
  deriving Repr, Inhabited

def Slot.beq : Slot → Slot → Bool
  | .obj i, .obj j | .usize i, .usize j => i == j
  | .scalar w o t, .scalar w' o' t' => w == w' && o == o' && t == t'
  | .obj _, _ | .usize _, _ | .scalar .., _ => false

instance : BEq Slot := ⟨Slot.beq⟩

mutual
def Ty.sameStorage : Ty → Ty → Bool
  | .struct n r, .struct m s =>
    n == m && Ty.sameRecord r s
  | .arr a, .arr b => Ty.sameStorage a b
  | a, b => catchall% a == b
def Ty.sameRecord : Rec → Rec → Bool
  | ⟨l, fs, plc, ps⟩, ⟨l', fs', plc', ps'⟩ =>
    l == l' && plc == plc' && ps == ps' && Ty.sameFields fs fs'
def Ty.sameFields : List (Slot × Ty) → List (Slot × Ty) → Bool
  | [], [] => true
  | (s, t) :: xs, (s', t') :: ys =>
    Ty.sameSlot s s' && Ty.sameStorage t t' && Ty.sameFields xs ys
  | _, _ => false
def Ty.sameSlot : Slot → Slot → Bool
  | .scalar w o t, .scalar w' o' t' => w == w' && o == o' && Ty.sameStorage t t'
  | s, s' => s == s'
end

def Ty.sameRep (a b : Ty) : Bool :=
  a.sameStorage b || ((a matches .bool | .u8) && (b matches .bool | .u8))

def Slot.hashOf : Slot → UInt64
  | .obj i => mixHash 0 (Hashable.hash i)
  | .usize i => mixHash 1 (Hashable.hash i)
  | .scalar w o t => mixHash (mixHash (mixHash 2 (Hashable.hash w)) (Hashable.hash o)) (Hashable.hash t)

instance : Hashable Slot := ⟨Slot.hashOf⟩

instance : Repr Slot := ⟨Ty.reprSlot⟩

def Slot.Of.withTy {α : Type} (t : Ty) : Slot.Of α → Slot
  | .obj i => .obj i
  | .usize i => .usize i
  | .scalar w o _ => .scalar w o t

namespace Layout

def plainPlc : Rec.Plc := ⟨.c none, false⟩

def structRec (cidx : Nat) (fs : List (Slot × Ty)) (abi : Option CAbi := none) (params : List Nat := []) : Rec := { lean := .ctor cidx, fields := fs, plc := ⟨.c abi, false⟩, params }

def fixedRec (fs : List (Slot × Ty)) : Rec := { lean := .array, fields := fs, plc := ⟨.c none, false⟩ }

def leanRec (cidx : Nat) (fs : List (Slot × Ty)) (params : List Nat := []) : Rec := { lean := .ctor cidx, fields := fs, plc := ⟨.lean, false⟩, params }

def hplRec (cidx : Nat) (fs : List (Slot × Ty)) (params : List Nat := []) : Rec := { lean := .ctor cidx, fields := fs, plc := ⟨.hpl, false⟩, params }

def planar (r : Rec) : Rec := { r with plc := ⟨r.order, true⟩ }

end Layout

instance : Inhabited Rec := ⟨Layout.fixedRec []⟩

instance : Repr Rec := ⟨fun r _ => reprFields [("lean", repr r.lean), ("fields", repr r.fields), ("order", repr r.order), ("planar", repr r.planar), ("params", repr r.params)]⟩

instance : Hashable Rec := ⟨fun r => mixHash (mixHash (mixHash (mixHash (hash r.lean) (hash r.fields)) (hash r.order)) (hash r.planar)) (hash r.params)⟩

structure AdtInfo where
  name : Ty.Key
  ctors : List Rec
  deep : Bool
  byValue : Bool := false
  deriving Repr, Inhabited

structure Ty.Into where
  arr : Bool := true
  adt : Bool := true
  sum : Bool := true

def AdtInfo.fieldTys (a : AdtInfo) : List Ty := a.ctors.flatMap fun c => c.fields.map (·.2)

def AdtInfo.vals (a : AdtInfo) : List (List Ty) := if a.byValue then a.ctors.map (·.fields.map (·.2)) else []

def AdtInfo.byValueTys (a : AdtInfo) : List Ty := a.vals.flatten

@[specialize] def Ty.foldIn {β : Type} (adts : Std.HashMap Ty.Key AdtInfo) (into : Ty.Into) (f : β → Ty → β) (sa ss : List Ty.Key) (b : β) (t : Ty) : β :=
  let b := f b t
  match t with
  | .struct _ r => r.fields.attach.foldl (fun b ⟨p, _⟩ => Ty.foldIn adts into f sa ss b p.2) b
  | .arr e => if into.arr then Ty.foldIn adts into f sa ss b e else b
  | .adt n =>
    if into.adt then
      if _hs : sa.contains n then b
      else match _h : adts[n]? with
        | some a => a.fieldTys.foldl (fun b u => Ty.foldIn adts into f (n :: sa) ss b u) b
        | none => b
    else b
  | .sum n =>
    if into.sum then
      if _hs : ss.contains n then b
      else match _h : adts[n]? with
        | some a => a.byValueTys.foldl (fun b u => Ty.foldIn adts into f sa (n :: ss) b u) b
        | none => b
    else b
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => b
termination_by (unseen adts.keys sa + unseen adts.keys ss, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; have := unseen_lt_keys _h _hs; omega)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem ‹_ ∈ r.fields›; rcases r with ⟨l, fs, o, ps⟩; rcases p with ⟨s, t⟩; simp_all; omega)
    | (apply Prod.Lex.right; simp)

@[inline] def Ty.fold {β : Type} (adts : Std.HashMap Ty.Key AdtInfo) (into : Ty.Into) (f : β → Ty → β) (b : β) (t : Ty) : β :=
  Ty.foldIn adts into f [] [] b t

@[inline] def Ty.any (adts : Std.HashMap Ty.Key AdtInfo) (into : Ty.Into) (p : Ty → Bool) (t : Ty) : Bool :=
  Ty.fold adts into (fun b u => b || p u) false t

@[inline] def Ty.every (adts : Std.HashMap Ty.Key AdtInfo) (into : Ty.Into) (p : Ty → Bool) (t : Ty) : Bool :=
  Ty.fold adts into (fun b u => b && p u) true t

def Ty.leaves (t : Ty) : List Ty :=
  (Ty.fold {} { arr := false, adt := false, sum := false } (fun acc u => if u matches .struct .. then acc else acc.push u) #[] t).toList

def Ty.holds (t : Ty) : Bool := Ty.any {} { arr := false, adt := false, sum := false } (· matches .obj | .int | .arr _ | .adt _ | .sum _) t

def Ty.hasArr (t : Ty) : Bool := Ty.any {} { arr := false, adt := false, sum := false } (· matches .arr _) t

structure Ty.Reach where
  under : List Ty := []
  twice : List Ty := []
  unknown : Bool := false
  deriving Inhabited

namespace Ty.Reach

def add (xs ys : List Ty) : List Ty := ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

def join (a b : Ty.Reach) : Ty.Reach :=
  { under := add a.under b.under, twice := add a.twice b.twice, unknown := a.unknown || b.unknown }

def beside (xs : List Ty.Reach) : Ty.Reach :=
  xs.foldl (fun acc x => let j := acc.join x; { j with twice := add j.twice (x.under.filter acc.under.contains) }) {}

def size (a : Ty.Reach) : Nat := a.under.length + a.twice.length + (if a.unknown then 1 else 0)

end Ty.Reach

def Ty.reach (tab : Std.HashMap Ty.Key Ty.Reach) : Ty → Ty.Reach
  | t@(.arr e) => let x := Ty.reach tab e; { x with under := Ty.Reach.add [t] x.under, twice := Ty.Reach.add x.twice x.under }
  | .struct _ r => Ty.Reach.beside (r.fields.attach.map fun ⟨p, _⟩ => Ty.reach tab p.2)
  | t@(.adt n) => let x := tab[n]?.getD { unknown := true }; { x with under := Ty.Reach.add [t] x.under }
  | .sum n => tab[n]?.getD { unknown := true }
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => {}

structure Ty.Shares where
  tab : Std.HashMap Ty.Key Ty.Reach := {}

def Ty.Shares.ctors (tab : Std.HashMap Ty.Key Ty.Reach) (a : AdtInfo) : Ty.Reach :=
  a.ctors.foldl (fun acc c => acc.join (Ty.Reach.beside (c.fields.map fun f => Ty.reach tab f.2))) {}

def Ty.Shares.of (adts : List AdtInfo) : Ty.Shares :=
  let step (tab : Std.HashMap Ty.Key Ty.Reach) := adts.foldl (fun m a => m.insert a.name (Ty.Shares.ctors tab a)) {}
  let size (tab : Std.HashMap Ty.Key Ty.Reach) := adts.foldl (fun s a => s + ((tab[a.name]?.map Ty.Reach.size).getD 0)) 0
  let rec go : Nat → Std.HashMap Ty.Key Ty.Reach → Std.HashMap Ty.Key Ty.Reach
    | 0, _ => {}
    | k + 1, tab => let next := step tab; if size next == size tab then tab else go k next
  { tab := go (2 * adts.length + 3) (adts.foldl (fun m a => m.insert a.name {}) {}) }

def Ty.Shares.scope (s : Ty.Shares) (t : Ty) : Bool :=
  let x := Ty.reach s.tab t
  x.unknown || !x.twice.isEmpty

def Ty.movable (t : Ty) : Bool := t matches .int | .struct .. | .arr _ | .adt _ | .sum _

inductive Ty.Place where
  | word | float | wide
  | inline (strided : Bool)
  | sum | lean | tagged
  | heap (cell : Bool)
  | array (lean : Bool)
  deriving BEq, Repr, Inhabited

def Ty.Place.ptr (p : Ty.Place) : Bool := p matches .lean | .tagged | .heap _ | .array _

def Ty.place : Ty → Ty.Place
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize => .word
  | .f64 | .f32 => .float
  | .u128 => .wide
  | t@(.struct ..) => .inline (t.leaves.all (·.fieldClass == .ptr))
  | .sum _ => .sum
  | .obj => .lean
  | .int => .tagged
  | .adt n => .heap (n matches .cell _)
  | .arr e => .array e.place.ptr

def Ty.isObj (t : Ty) : Bool := t.place matches .lean | .tagged | .heap _ | .array _

def Ty.isScalar (t : Ty) : Bool := t.place matches .word | .float

def Ty.isWord (t : Ty) : Bool := t.place matches .word

def Ty.ptrElem (t : Ty) : Bool := t.place.ptr

def Ty.isCell (t : Ty) : Bool := t.place matches .heap true

def Ty.keptInSlot (t : Ty) : Bool := t.place matches .heap _ | .array _

def Ty.strided (t : Ty) : Bool := t.place matches .inline true

def Ty.leanObj (t : Ty) : Bool := t.place matches .lean | .heap true | .array true

def Ty.at? : Ty → List Nat → Option Ty
  | t, [] => some t
  | .struct _ r, i :: p => (r.fields[i]?).bind fun f => Ty.at? f.2 p
  | _, _ :: _ => catchall% none

def Ty.fieldCount : Ty → Nat
  | .struct _ r => r.fields.length
  | _ => catchall% 0

def Ty.leafPaths : Ty → List (List Nat × Ty)
  | .struct _ r => (r.fields.attach.map fun ⟨f, _⟩ => Ty.leafPaths f.2).zipIdx.flatMap fun (ls, i) => ls.map fun (p, t) => (i :: p, t)
  | t@.bool | t@.u8 | t@.u16 | t@.u32 | t@.u64 | t@.usize | t@.f64 | t@.f32 | t@.obj | t@.int | t@(.arr _) | t@(.adt _) | t@(.sum _) | t@.u128 => [([], t)]
decreasing_by
  have h := List.sizeOf_lt_of_mem ‹f ∈ r.fields›
  rcases r with ⟨l, fs, o, ps⟩
  rcases f with ⟨s, t⟩
  simp_all
  omega

def Ty.splits (t : Ty) : Bool := (t matches .struct ..) && t.leaves.any (·.fieldClass == .ptr)

structure Rec.Leaf where
  path : List Nat
  slot : Slot
  ty : Ty
  deriving Repr, Inhabited, BEq

def Rec.hplLayoutOn (d : Gear.Layout.Data) (fs : List (Slot × Ty)) : Hdr × List (Slot × List Rec.Leaf) :=
  let parts := fs.map fun f => if f.2.splits then f.2.leafPaths else [([], f.2)]
  let flat := parts.flatten
  let gs := flat.map fun f => Ty.cellField d f.2
  let p := Gear.Layout.cell gs
  let nObj := (gs.filter (·.cls == .ptr)).length
  let nUs := (gs.filter (·.cls == .word)).length
  let start := Gear.Layout.areaStart gs
  let slots := ((flat.zip gs).zip p.offsets).map fun (((_, t), g), o) => match g.cls with
    | .ptr => Slot.Of.obj (o / d.ptr)
    | .word => Slot.Of.usize (nObj + (o - nObj * d.ptr) / d.word)
    | .scalar => Slot.Of.scalar (nObj + nUs) (o - start) t
  let step (acc : Array (Slot × List Rec.Leaf) × List Slot) (q : ((Slot × Ty) × List (List Nat × Ty)) × Nat) :=
    let (((_, t), ps), i) := q
    let here := acc.2.take ps.length
    let rest := acc.2.drop ps.length
    if t.splits then (acc.1.push (Slot.Of.scalar 0 i t, (ps.zip here).map fun ((path, lt), s) => ({ path, slot := s, ty := lt } : Rec.Leaf)), rest)
    else (acc.1.push (here.headD (Slot.Of.obj 0), []), rest)
  (⟨nObj, nUs, p.size - start⟩, ((fs.zip parts).zipIdx.foldl step (#[], slots)).1.toList)

def Rec.Of.layout (r : Rec) : Hdr × List (Slot × List Rec.Leaf) :=
  match r.order with
  | .hpl => Rec.hplLayoutOn .lp64 r.fields
  | .lean | .c _ => (r.leanHdr, r.fields.map fun f => (f.1, []))

def Rec.Of.place (r : Rec) : Hdr × List Slot :=
  let l := r.layout
  (l.1, l.2.map (·.1))

structure Rec.Field where
  lean : Slot
  ours : Slot
  ty : Ty
  leaves : List Rec.Leaf := []
  param : Bool := false
  deriving Repr, Inhabited, BEq

@[inline] private def Rec.Of.paramWith {α : Type} (r : Rec.Of α) (contains : Nat → Bool) : Slot.Of α → Bool
  | .obj j => r.lean == .array || contains j
  | .usize _ | .scalar .. => false

def Rec.Of.paramAt {α : Type} (r : Rec.Of α) : Slot.Of α → Bool := r.paramWith r.params.contains

def Rec.Of.placement (r : Rec) : Hdr × List Rec.Field :=
  let (hdr, slots) := r.layout
  let params := Std.HashSet.ofList r.params
  let field : (Slot × Ty) → (Slot × List Rec.Leaf) → Rec.Field := fun (l, t) (o, ls) =>
    { lean := l, ours := o, ty := t, leaves := ls, param := r.paramWith params.contains l }
  (hdr, List.zipWith field r.fields slots)

def Rec.Of.placed (r : Rec) : List Rec.Field := r.placement.2

def Rec.Field.slots (f : Rec.Field) : List (Slot × Ty) :=
  if f.leaves.isEmpty then [(f.ours, f.ty)] else f.leaves.map fun l => (l.slot, l.ty)

def Rec.Of.cellSlots (r : Rec) : List (Slot × Ty) := r.placed.flatMap Rec.Field.slots

def Rec.Field.prefixes (f : Rec.Field) : List (List Nat × Ty) :=
  ((f.leaves.flatMap fun l => (List.range l.path.length).map fun n => l.path.take n).eraseDups).filterMap fun p => (f.ty.at? p).map (p, ·)

inductive Ty.Leg where
  | keep
  | scalar
  | slotBox
  | image
  deriving BEq, Repr, Inhabited

def Ty.leg (shaped : Std.HashSet Ty.Key) (slot : Bool) : Ty → Ty.Leg
  | .obj => .keep
  | .adt k => if slot || shaped.contains k then .keep else .image
  | .arr e => if slot || e == .obj || e.keptInSlot then .keep else .image
  | .struct _ r => if slot && r.lean != .array then .slotBox else .image
  | .sum _ => if slot then .slotBox else .image
  | .int | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => .scalar

def Ty.sameBox (adts : Std.HashMap Ty.Key AdtInfo) (shaped : Std.HashSet Ty.Key) (seen : List Ty.Key) (t : Ty) : Bool :=
  match t with
  | .struct _ r =>
    r.fields.attach.all fun ⟨p, _⟩ => !(p.1 matches .obj _) || r.paramAt p.1 || Ty.sameBox adts shaped seen p.2
  | .sum n =>
    if _hs : seen.contains n then false else
    match _h : adts[n]? with
    | some a => a.ctors.all fun r => r.fields.all fun (s, u) =>
        !(s matches .obj _) || r.paramAt s || Ty.sameBox adts shaped (n :: seen) u
    | none => false
  | _ => catchall% Ty.leg shaped false t == Ty.leg shaped true t
termination_by (unseen adts.keys seen, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; exact unseen_lt_keys _h _hs)
    | (apply Prod.Lex.right; have := Rec.Of.sizeOf_snd_lt ‹_ ∈ r.fields›; simp; omega)

def AdtInfo.leanEdges (a : AdtInfo) : Option (List Ty.Key) :=
  if a.byValue then none else
  a.ctors.foldlM (init := []) fun acc c =>
    let (hdr, fields) := c.placement
    if hdr != c.leanHdr then none else
    fields.foldlM (init := acc) fun acc f =>
      if f.ours != f.lean || !f.leaves.isEmpty then none
      else if !(f.lean matches .obj _) then some acc
      else match Ty.leg {} f.param f.ty, f.ty with
        | .keep, _ => some acc
        | .image, .adt k => some (k :: acc)
        | _, _ => catchall% none

def Ty.leanShaped (adts : Std.HashMap Ty.Key AdtInfo) : Std.HashSet Ty.Key :=
  let candidates : Graph Ty.Key := adts.fold (fun g k a => match a.leanEdges with
    | some ks => g.insert k ks
    | none => g) {}
  candidates.greatestClosed

structure Src where
  fn : Lean.Name
  line : Nat
  col : Nat
  assume : Option (Nat × Nat) := none
  deriving Repr, Inhabited, BEq

structure Ty.Data where
  head : Lean.Name
  arity : Nat
  ctors : List (List (Slot × Ty.Lean))
  deriving Inhabited, Repr

def Ty.Data.product? (h : Lean.Name) (n : Nat) : Option Ty.Data :=
  if h == Ty.productHead then some { head := h, arity := n, ctors := [(List.range n).map fun i => (.obj i, .var i)] } else none

mutual
def Ty.Lean.headsTo (acc : List Lean.Name) : Ty.Lean → List Lean.Name
  | .app h _ as => h :: Ty.Lean.headsOfTo acc as
  | .arrow d c => Ty.Lean.headsTo (Ty.Lean.headsTo acc c) d
  | .mdata _ t | .sized _ t | .bounded _ t => Ty.Lean.headsTo acc t
  | .nat _ | .other _ | .var _ => acc
def Ty.Lean.headsOfTo (acc : List Lean.Name) : List Ty.Lean → List Lean.Name
  | [] => acc
  | t :: ts => Ty.Lean.headsTo (Ty.Lean.headsOfTo acc ts) t
end

def Ty.Lean.heads (t : Ty.Lean) : List Lean.Name := Ty.Lean.headsTo [] t

mutual
def Ty.Lean.varsTo (acc : List Nat) : Ty.Lean → List Nat
  | .var i => i :: acc
  | .app _ _ as => Ty.Lean.varsOfTo acc as
  | .arrow d c => Ty.Lean.varsTo (Ty.Lean.varsTo acc c) d
  | .mdata _ t | .sized _ t | .bounded _ t => Ty.Lean.varsTo acc t
  | .nat _ | .other _ => acc
def Ty.Lean.varsOfTo (acc : List Nat) : List Ty.Lean → List Nat
  | [] => acc
  | t :: ts => Ty.Lean.varsTo (Ty.Lean.varsOfTo acc ts) t
end

def Ty.Lean.headsOf (ts : List Ty.Lean) : List Lean.Name := Ty.Lean.headsOfTo [] ts

@[exhaustive] inductive CArg where
  | val (name : String) (ty : Ty) (signed : Bool)
  | arr (name : String) (elem : Ty) (signed : Bool) (const : Bool)
  | sarr (name : String) (elem : Ty) (const : Bool)
  | unit (name : String)
  | ref (name : String) (ty : Ty) (signed : Bool)
  | out (name : String) (ty : Ty) (signed : Bool)
  | str (name : String)
  | cell (name : String) (ty : Ty) (signed : Bool)
  | ring (name : String) (ty : Ty) (signed : Bool) (cap : Nat)
  | fn (name : String) (sig : String)
  deriving Repr, Inhabited, BEq

inductive Boundary.Site where
  | leanParam
  | leanResult
  | externParam (declared : Ty) (erased : Bool) (poly : Bool)
  | papArg (typedEntry : Bool)
  | apArg
  | cffiArg (arg : Option CArg)
  | taskPayload
  | cloLeanEntry (captured : Bool)
  | constRead
  | callback
  | externResult (poly : Bool)
  | erased
  deriving Repr, Inhabited, BEq

structure Boundary.Sigs where
  visible : Lean.Name → Bool := fun _ => false
  callbacks : Std.HashSet Lean.Name := {}
  entry : Lean.Name → Option Nat := fun _ => none
  declared : Lean.Name → Option Nat → Option (Ty.Lean × Ty) := fun _ _ => none

inductive Conversion.Edge where
  | arg (fn : Lean.Name) (i : Nat)
  | result (fn : Lean.Name)
  | param (i : Nat)
  | capture (fn : Lean.Name) (i : Nat)
  | field (ctor : Nat) (slot : Slot)
  | component (i : Nat)
  | element (i : Nat)
  | operation (o : AOp) (i : Nat)
  | applyFn
  | applyArg (i : Nat)
  | applyResult
  | join (j : JoinId) (i : Nat)
  | ret
  | scrut
  | localValue
  deriving Inhabited, Repr, BEq

inductive Conversion.Op where
  | box
  | unbox
  | boxReuse
  | natBox
  | natSmall
  | retag
  | toFixed
  | ofFixed
  | fields
  | ofCtor
  | sum
  | rebuild
  deriving Inhabited, Repr, BEq

structure Conversion.End where
  key : Ty.Lean
  lay : Ty
  deriving Inhabited, Repr, BEq

structure Conversion where
  src : Conversion.End
  dst : Conversion.End
  edge : Conversion.Edge
  op : Conversion.Op
  site : Option Boundary.Site
  deriving Inhabited, Repr, BEq

def Conversion.coerce (key : Ty.Lean) (hv want : Ty) (edge : Conversion.Edge) (site : Option Boundary.Site) : Conversion :=
  ⟨⟨key, hv⟩, ⟨key, want⟩, edge, if hv == .obj then .unbox else .box, site⟩

namespace Place

inductive LTy where
  | scalar
  | leaf
  | var (i : Nat) (args : List LTy)
  | data (name : String) (args : List LTy)
  | array (elem : LTy)
  | fn (params : List LTy) (res : LTy)
  | lam (arity : Nat) (body : LTy)
  | any
  | never
  deriving Repr, Inhabited

mutual
def LTy.beq : LTy → LTy → Bool
  | .scalar, .scalar | .leaf, .leaf | .any, .any | .never, .never => true
  | .var i as, .var j bs => i == j && LTy.beqs as bs
  | .data n as, .data m bs => n == m && LTy.beqs as bs
  | .array a, .array b => LTy.beq a b
  | .fn ps r, .fn qs s => LTy.beqs ps qs && LTy.beq r s
  | .lam k a, .lam l b => k == l && LTy.beq a b
  | .scalar, _ | .leaf, _ | .var .., _ | .data .., _ | .array _, _ | .fn .., _ | .lam .., _ | .any, _ | .never, _ => false
def LTy.beqs : List LTy → List LTy → Bool
  | [], [] => true
  | a :: as, b :: bs => LTy.beq a b && LTy.beqs as bs
  | [], _ :: _ | _ :: _, [] => false
end

mutual
theorem LTy.beq_eq : ∀ a b : LTy, LTy.beq a b = true ↔ a = b
  | .scalar, b | .leaf, b | .any, b | .never, b => by cases b <;> simp [LTy.beq]
  | .var i as, b => by cases b <;> simp [LTy.beq, LTy.beqs_eq as]
  | .data n as, b => by cases b <;> simp [LTy.beq, LTy.beqs_eq as]
  | .array a, b => by cases b <;> simp [LTy.beq, LTy.beq_eq a]
  | .fn ps r, b => by cases b <;> simp [LTy.beq, LTy.beqs_eq ps, LTy.beq_eq r]
  | .lam k a, b => by cases b <;> simp [LTy.beq, LTy.beq_eq a]
theorem LTy.beqs_eq : ∀ as bs : List LTy, LTy.beqs as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [LTy.beqs]
  | a :: as, bs => by cases bs <;> simp [LTy.beqs, LTy.beq_eq a, LTy.beqs_eq as]
end

instance : DecidableEq LTy := fun a b => decidable_of_iff _ (LTy.beq_eq a b)

mutual
def LTy.hashOf : LTy → UInt64
  | .scalar => 0
  | .leaf => 1
  | .var i as => LTy.hashList (mixHash 2 (hash i)) as
  | .data n as => LTy.hashList (mixHash 3 (hash n)) as
  | .array e => mixHash 4 (LTy.hashOf e)
  | .fn ps r => mixHash (LTy.hashList 5 ps) (LTy.hashOf r)
  | .any => 6
  | .never => 8
  | .lam k b => mixHash (mixHash 7 (hash k)) (LTy.hashOf b)
def LTy.hashList (r : UInt64) : List LTy → UInt64
  | [] => r
  | t :: ts => LTy.hashList (mixHash r (LTy.hashOf t)) ts
end

instance : Hashable LTy := ⟨LTy.hashOf⟩

mutual
def LTy.shift (d c : Nat) : LTy → LTy
  | .var i as => .var (if i < c then i else i + d) (LTy.shifts d c as)
  | .data n as => .data n (LTy.shifts d c as)
  | .array e => .array (LTy.shift d c e)
  | .fn ps r => .fn (LTy.shifts d c ps) (LTy.shift d c r)
  | .lam k b => .lam k (LTy.shift d (c + k) b)
  | .scalar => .scalar
  | .leaf => .leaf
  | .any => .any
  | .never => .never
def LTy.shifts (d c : Nat) : List LTy → List LTy
  | [] => []
  | t :: ts => LTy.shift d c t :: LTy.shifts d c ts
end

def LTy.app : LTy → List LTy → LTy
  | t, [] => t
  | .var i bs, a :: as => .var i (bs ++ a :: as)
  | .data n bs, a :: as => .data n (bs ++ a :: as)
  | .scalar, _ :: _ | .leaf, _ :: _ | .array _, _ :: _ | .fn .., _ :: _ | .lam .., _ :: _ | .any, _ :: _ | .never, _ :: _ => .any

mutual
def LTy.beta (c : Nat) (as : List LTy) : LTy → LTy
  | .var i bs =>
    if i < c then .var i (LTy.betas c as bs)
    else
      match as[i - c]? with
      | some t => (t.shift c 0).app (LTy.betas c as bs)
      | none => .var (i - as.length) (LTy.betas c as bs)
  | .data n bs => .data n (LTy.betas c as bs)
  | .array e => .array (LTy.beta c as e)
  | .fn ps r => .fn (LTy.betas c as ps) (LTy.beta c as r)
  | .lam k b => .lam k (LTy.beta (c + k) as b)
  | .scalar => .scalar
  | .leaf => .leaf
  | .any => .any
  | .never => .never
def LTy.betas (c : Nat) (as : List LTy) : List LTy → List LTy
  | [] => []
  | t :: ts => LTy.beta c as t :: LTy.betas c as ts
end

def LTy.apply : LTy → List LTy → LTy
  | t, [] => t
  | .lam k b, as => if k = as.length then b.beta 0 as else .any
  | .scalar, as => LTy.scalar.app as
  | .leaf, as => LTy.leaf.app as
  | .var i bs, as => (LTy.var i bs).app as
  | .data n bs, as => (LTy.data n bs).app as
  | .array e, as => (LTy.array e).app as
  | .fn ps r, as => (LTy.fn ps r).app as
  | .any, as => LTy.any.app as
  | .never, as => LTy.never.app as

mutual
def LTy.instAt (c : Nat) (σ : List LTy) : LTy → LTy
  | .var i bs =>
    if i < c then .var i (LTy.instsAt c σ bs)
    else
      match σ[i - c]? with
      | some t => (t.shift c 0).apply (LTy.instsAt c σ bs)
      | none => .any
  | .data n bs => .data n (LTy.instsAt c σ bs)
  | .array e => .array (LTy.instAt c σ e)
  | .fn ps r => .fn (LTy.instsAt c σ ps) (LTy.instAt c σ r)
  | .lam k b => .lam k (LTy.instAt (c + k) σ b)
  | .scalar => .scalar
  | .leaf => .leaf
  | .any => .any
  | .never => .never
def LTy.instsAt (c : Nat) (σ : List LTy) : List LTy → List LTy
  | [] => []
  | t :: ts => LTy.instAt c σ t :: LTy.instsAt c σ ts
end

def LTy.inst (σ : List LTy) (t : LTy) : LTy := t.instAt 0 σ

mutual
def LTy.closedAt (c : Nat) : LTy → Bool
  | .var i bs => i < c && LTy.closedsAt c bs
  | .data _ bs => LTy.closedsAt c bs
  | .array e => LTy.closedAt c e
  | .fn ps r => LTy.closedsAt c ps && LTy.closedAt c r
  | .lam k b => LTy.closedAt (c + k) b
  | .scalar | .leaf | .any | .never => true
def LTy.closedsAt (c : Nat) : List LTy → Bool
  | [] => true
  | t :: ts => LTy.closedAt c t && LTy.closedsAt c ts
end

def LTy.closed (t : LTy) : Bool := t.closedAt 0

mutual
def LTy.hasNever : LTy → Bool
  | .never => true
  | .var _ bs | .data _ bs => LTy.hasNevers bs
  | .array e => LTy.hasNever e
  | .fn ps r => LTy.hasNevers ps || LTy.hasNever r
  | .lam _ b => LTy.hasNever b
  | .scalar | .leaf | .any => false
def LTy.hasNevers : List LTy → Bool
  | [] => false
  | t :: ts => LTy.hasNever t || LTy.hasNevers ts
end

def LTy.isFn : LTy → Bool
  | .fn .. => true
  | .scalar | .leaf | .var .. | .data .. | .array _ | .lam .. | .any | .never => false

def LTy.bareVar : LTy → Bool
  | .var _ [] => true
  | .var _ (_ :: _) | .scalar | .leaf | .data .. | .array _ | .fn .. | .lam .. | .any | .never => false

def LTy.closure : LTy := .fn [] .any

def LTy.arrow (ps : List LTy) (r : LTy) : LTy :=
  match r with
  | .fn qs s => if qs.isEmpty then .fn ps r else .fn (ps ++ qs) s
  | .scalar | .leaf | .var .. | .data .. | .array _ | .lam .. | .any | .never => .fn ps r

def LTy.applied : LTy → Nat → Option LTy
  | .fn ps r, k =>
    if ps.isEmpty then none
    else if k < ps.length then some (.fn (ps.drop k) r)
    else if k == ps.length then some r
    else LTy.applied r (k - ps.length)
  | .scalar, _ | .leaf, _ | .var .., _ | .data .., _ | .array _, _ | .lam .., _ | .any, _ | .never, _ => none

def LTy.argTys : LTy → List LTy
  | .fn ps r => ps ++ LTy.argTys r
  | .scalar | .leaf | .var .. | .data .. | .array _ | .lam .. | .any | .never => []

structure LField where
  ty : LTy
  lean : Slot
  deriving Repr, Inhabited, BEq

structure LData where
  name : String
  params : List Nat := []
  ctors : List (List LField)
  deriving Repr, Inhabited, BEq

inductive ObjectFacts where
  | slots (count : Nat) (drop : Option Ty.Lean)
  | dropTy (key : Ty.Lean)
  deriving Repr, Inhabited, BEq

def ObjectFacts.of (count : Option Nat) (drop : Option Ty.Lean) : Option ObjectFacts :=
  match count with
  | some n => some (.slots n drop)
  | none => drop.map .dropTy

def ObjectFacts.objs : ObjectFacts → Option Nat
  | .slots n _ => some n
  | .dropTy _ => none

def ObjectFacts.dropKey : ObjectFacts → Option Ty.Lean
  | .slots _ drop => drop
  | .dropTy key => some key

structure Facts where
  object : Option ObjectFacts := none
  selem : Bool := false
  sscalar : Bool := false
  nat : Bool := false
  range : Bool := false
  heap : Bool := false
  lbFrame : Bool := false
  pool : Bool := false
  eager : Option (Nat × Nat × Nat × Nat) := none
  keep : Option (Nat × Nat × Nat × Nat) := none
  inPlace : List (Slot × Var) := []
  name : Option Lean.Name := none
  src : Option Src := none
  deriving Inhabited, BEq

def Facts.shown (f : Facts) : List (String × Std.Format) :=
  (match f.object with | some o => [("object", repr o)] | none => []) ++
    (if f.selem then [("selem", repr true)] else []) ++ (if f.sscalar then [("sscalar", repr true)] else []) ++
    (if f.nat then [("nat", repr true)] else []) ++ (if f.range then [("range", repr true)] else []) ++
    (if f.heap then [("heap", repr true)] else []) ++ (if f.lbFrame then [("lbFrame", repr true)] else []) ++
    (if f.pool then [("pool", repr true)] else []) ++
    (match f.eager with | some s => [("eager", repr (some s))] | none => []) ++
    (match f.keep with | some s => [("keep", repr (some s))] | none => []) ++
    (if f.inPlace.isEmpty then [] else [("inPlace", repr f.inPlace)]) ++
    (match f.name with | some n => [("name", repr (some n))] | none => []) ++
    (match f.src with | some s => [("src", repr (some s))] | none => [])

instance : Repr Facts := ⟨fun f _ => reprFields f.shown⟩

def Facts.semantic (f : Facts) : Facts := { f with name := none, src := none }

inductive Hint where
  | absent
  | stated (ty : Ty)
  | inferred (ty : Ty)
  deriving BEq, Inhabited, Repr

@[inline] def Hint.ty : Hint → Option Ty
  | .absent => none
  | .stated t | .inferred t => some t

def Hint.map (f : Ty → Ty) : Hint → Hint
  | .absent => .absent
  | .stated t => .stated (f t)
  | .inferred t => .inferred (f t)

structure TL where
  ty : LTy
  lay : Ty
  facts : Facts := {}
  annotation : Hint := .absent
  key : Ty.Lean
  deriving Inhabited

@[inline] def TL.hint (t : TL) : Option Ty := t.annotation.ty

@[inline] def TL.inferred (t : TL) : Option Ty :=
  match t.annotation with
  | .inferred h => some h
  | .stated _ | .absent => none

def TL.want (t : TL) : Option Ty :=
  match t.hint with
  | some h => if h.tupOnly then none else t.hint
  | none => none

def TL.thint (t : TL) : Option Ty :=
  match t.hint with
  | some h => if h.tupOnly then t.hint else none
  | none => none

instance : Repr TL := ⟨fun t _ => reprFields ([("ty", repr t.ty), ("lay", repr t.lay)] ++ [("key", repr t.key.render)] ++ (if t.facts == {} then [] else [("facts", repr t.facts)]) ++
  (match t.want with | some w => [("want", repr w)] | none => []) ++ match t.thint with | some w => [("thint", repr w)] | none => [])⟩

def TL.beq (a b : TL) : Bool := a.ty == b.ty && a.lay == b.lay && a.facts == b.facts && a.annotation == b.annotation && a.key == b.key

def TL.semantic (t : TL) : TL := { t with facts := t.facts.semantic }

def TL.beqs : List (Var × TL) → List (Var × TL) → Bool
  | [], [] => true
  | (x, t) :: ps, (x', t') :: ps' => x == x' && (t.beq t' && TL.beqs ps ps')
  | [], _ :: _ | _ :: _, [] => false

def LTy.ofLay (t : Ty) : LTy := if t == .int then .leaf else if t.holds then .any else .scalar

def TL.stated (key : Ty.Lean) (lay : Ty) : TL := { ty := .ofLay lay, lay, key }

def TL.usize : TL := .stated .usizeTy .usize
def TL.bool : TL := .stated .boolTy .bool
def TL.cmp : TL := .stated .boolTy .u8
def TL.u8 : TL := .stated .u8Ty .u8
def TL.u32 : TL := .stated .u32Ty .u32
def TL.u64 : TL := .stated .u64Ty .u64
def TL.erased : TL := .stated .erasedTy .obj
def TL.nat : TL := { ty := .leaf, lay := .obj, key := .natTy }
def TL.natParam : TL := { TL.nat with facts := { nat := true } }
def TL.natWord (lay : Ty) : TL := .stated ((lay.bound?.map (Ty.Lean.bounded · .natTy)).getD .natTy) lay
def TL.internal : TL := .stated .anyTy .obj
def TL.u128 : TL := .stated .u128Ty .u128
def TL.string : TL := { ty := .leaf, lay := .obj, key := .const ``String }

def TL.withObject (t : TL) (o : Option ObjectFacts) : TL :=
  { t with facts := { t.facts with object := if t.lay == .obj then o else none } }

def TL.transfer (t : TL) (dst : TL) : Option ObjectFacts := do
  let o ← t.facts.object
  guard (t.lay == .obj && dst.lay == .obj && t.ty == dst.ty)
  guard (t.key == dst.key || t.key != .anyTy && t.key != .erasedTy && t.key.mergeEvidence? dst.key == some dst.key)
  guard (o.dropKey.all fun k => (k.mergeEvidence? dst.key).isSome)
  return o

def TL.retype (t : TL) (dst : TL) : TL :=
  if t.facts.object.isNone && dst.facts.object.isNone then dst else dst.withObject (t.transfer dst)

def TL.withKey (t : TL) (key : Ty.Lean) : TL := t.retype { t with key }

def TL.withTy (t : TL) (ty : LTy) : TL := t.retype { t with ty }

def TL.instTy (t : TL) (σ : List LTy) : TL := t.withTy (t.ty.inst σ)

def TL.relay (t : TL) (lay : Ty) : TL := t.retype { t with lay }

def TL.produced (t : TL) (lay : Ty) : TL := { t.relay lay with annotation := .absent }

def TL.annotate (t : TL) (h : Hint) : TL := { t with annotation := h }

def TL.setHint (t : TL) (h : Option Ty) : TL := t.annotate ((h.map Hint.stated).getD .absent)

def TL.setWant (t : TL) : Option Ty → TL
  | some h => t.setHint (some h)
  | none => if t.want.isSome then t.annotate .absent else t

def TL.addHint (t : TL) (h : Hint) : TL :=
  match h.ty with
  | some u => if t.want.isSome || u.tupOnly && t.hint.isSome then t else t.annotate h
  | none => t

def TL.keepHint (t : TL) (p : Ty → Bool) : TL :=
  if t.hint.all p then t else t.annotate .absent

theorem TL.excl (t : TL) : t.want.isSome → t.thint.isNone := by
  cases h : t.hint with
  | none => simp [TL.thint, h]
  | some u => by_cases hu : u.tupOnly <;> simp [TL.want, TL.thint, h, hu]

def TL.eraseTy (t : TL) : TL := { t with ty := .ofLay t.lay }

def LTy.copyable : LTy → Bool
  | .scalar | .leaf | .data .. | .array _ => true
  | .fn .. | .var .. | .lam .. | .any | .never => false

structure ComponentLayout where
  held : Std.HashMap Nat Ty := {}
  byLean : Std.HashMap (Nat × Slot) (List Nat) := {}
  arrays : List Bool := []

def ComponentLayout.ofAdt (a : AdtInfo) : ComponentLayout := Id.run do
  let mut held : Std.HashMap Nat Ty := {}
  let mut byLean : Std.HashMap (Nat × Slot) (List Nat) := {}
  let mut arrays := []
  for c in a.ctors do
    let (hdr, fields) := c.placement
    let mut direct : Std.HashSet Nat := {}
    for f in fields do
      for (s, t) in f.slots do
        if let .obj i := s then held := held.insertIfNew i t
      if let .obj i := f.ours then
        byLean := byLean.alter (c.cidx, f.lean) fun is => some (i :: is.getD [])
        if f.ty matches .arr _ then direct := direct.insert i
    if a.ctors matches [_] then arrays := (List.range hdr.objs).map direct.contains
  return { held, byLean, arrays }

def ComponentLayout.ofStruct (r : Rec) : ComponentLayout := Id.run do
  let mut held : Std.HashMap Nat Ty := {}
  let mut byLean : Std.HashMap (Nat × Slot) (List Nat) := {}
  for (l, t) in r.fields, i in [:r.fields.length] do
    held := held.insert i t
    byLean := byLean.alter (0, l) fun is => some (i :: is.getD [])
  return { held, byLean }

structure ComponentTypes where
  types : List LTy := []
  copyable : Bool := true

def ComponentTypes.add (ts : ComponentTypes) (t : LTy) : ComponentTypes :=
  { types := t :: ts.types, copyable := ts.copyable && t.copyable }

structure Components where
  layout : ComponentLayout
  types : Thunk (Std.HashMap Nat ComponentTypes)

def TL.components (data : Std.HashMap String LData) (adts : Std.HashMap Ty.Key (Thunk ComponentLayout)) (t : TL) : Components :=
  let layout : ComponentLayout := match t.lay with
    | .adt k => (adts[k]?.map (·.get)).getD {}
    | .struct _ r => .ofStruct r
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .sum _ | .u128 => {}
  let slots (k : Nat) (s : Slot) := match t.lay, s with
    | .obj, .obj i => [i]
    | _, _ => catchall% layout.byLean.getD (k, s) []
  let types : Thunk (Std.HashMap Nat ComponentTypes) := Thunk.mk fun _ => Id.run do
    let .data n args := t.ty | return {}
    let some d := data[n]? | return {}
    let mut types : Std.HashMap Nat ComponentTypes := {}
    for (fs, k) in d.ctors.zipIdx.reverse do
      for f in fs.reverse do
        for i in slots k f.lean do
          types := types.alter i fun ts => some ((ts.getD {}).add (f.ty.inst args))
    return types
  { layout, types }

def Components.compTys (cs : Components) (i : Nat) : List LTy := (cs.types.get.getD i {}).types

def Components.copiesAt (cs : Components) (i : Nat) : Bool :=
  cs.layout.held[i]?.any (· matches .arr _ | .int) || cs.types.get[i]?.any (·.copyable)

def TL.copies (t : TL) : Bool := t.lay matches .arr _ | .int | .adt _ || t.ty.copyable

end Place

instance : Coe Place.TL Ty := ⟨(·.lay)⟩

def Place.lays (ps : List (Var × Place.TL)) : List (Var × Ty) := ps.map fun p => (p.1, p.2.lay)

abbrev Ty.Held := Std.HashMap (Bool × Ty.Key) (Std.HashSet Ty.Key)

def Ty.heldAdd (h : Ty.Held) (acc : Std.HashSet Ty.Key) (t : Ty) : Std.HashSet Ty.Key :=
  Ty.fold {} { adt := false, sum := false } (fun acc u => match u with
    | .struct n .. => acc.insert n
    | .sum n => (h.getD (true, n) {}).fold (·.insert ·) acc
    | .adt n => (h.getD (false, n) {}).fold (·.insert ·) acc
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .u128 => acc) acc t

def Ty.heldRound (adts : Std.HashMap Ty.Key AdtInfo) (h : Ty.Held) : Ty.Held :=
  adts.fold (init := h) fun h n a =>
    let h := h.insert (false, n) (a.ctors.foldl (fun s c => c.fields.foldl (fun s f => Ty.heldAdd h s f.2) s) (h.getD (false, n) {}))
    h.insert (true, n) (a.vals.foldl (fun s fs => fs.foldl (Ty.heldAdd h) s) (h.getD (true, n) {}))

def Ty.heldTotal (h : Ty.Held) : Nat := h.fold (fun k _ s => k + s.size) 0

def Ty.heldFix (adts : Std.HashMap Ty.Key AdtInfo) : Nat → Ty.Held → Ty.Held
  | 0, h => h
  | k + 1, h => let h' := Ty.heldRound adts h; if Ty.heldTotal h' == Ty.heldTotal h then h else Ty.heldFix adts k h'

def Ty.heldStructs (adts : Std.HashMap Ty.Key AdtInfo) : Ty.Held := Ty.heldFix adts (2 * adts.size + 1) {}

def Ty.holdsStructIn (h : Ty.Held) (ns : List Ty.Key) (t : Ty) : Bool :=
  Ty.any {} { adt := false, sum := false } (fun
    | .struct n .. => ns.contains n
    | .sum n => ns.any (h.getD (true, n) {}).contains
    | .adt n => ns.any (h.getD (false, n) {}).contains
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .u128 => false) t

def Ty.holdsArr (adts : Std.HashMap Ty.Key AdtInfo) (t : Ty) : Bool := Ty.any adts { arr := false, adt := false } (· matches .arr _) t

def Ty.holdsRef (adts : Std.HashMap Ty.Key AdtInfo) (t : Ty) : Bool :=
  Ty.any adts { arr := false, adt := false } (fun
    | .sum n => !adts.contains n
    | .obj | .int | .arr _ | .adt _ => true
    | .struct .. | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => false) t

def Ty.key : Ty → Ty.Key
  | .struct k .. | .adt k | .sum k => k
  | t@(.bool ..) | t@(.u8 ..) | t@(.u16 ..) | t@(.u32 ..) | t@(.u64 ..) | t@(.usize ..) | t@(.f64 ..) | t@(.f32 ..) | t@(.obj ..)
  | t@(.int ..) | t@(.arr ..) | t@(.u128 ..) => .lean (.app (.mkSimple t.show) [] [])

def Ty.cAbi? : Ty → Option CAbi
  | .struct _ r => match r.order with
    | .c a => a
    | .lean | .hpl => none
  | _ => none

def Ty.planar : Ty → Bool
  | .struct _ r => r.planar
  | _ => false

def Ty.mapRecs (g : Ty.Key → Rec → Rec) : Ty → Ty
  | .struct k r => .struct k (g k { r with fields := r.fields.attach.map fun ⟨p, _⟩ => let t := Ty.mapRecs g p.2; (p.1.withTy t, t) })
  | .arr e => .arr (Ty.mapRecs g e)
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.adt _) | t@(.sum _) | t@(.u128) => t

def Ty.markPlanar (ks : List Ty.Key) : Ty → Ty := Ty.mapRecs fun k r => if ks.contains k then Layout.planar r else r

def CAbi.cname (a : CAbi) : String := a.name.toString.replace "." "_"

def Ty.cMembers (t : Ty) (a : CAbi) : List (String × Ty × Bool) :=
  match t with
  | .struct _ r => (a.members.zip r.fields).map fun ((n, sg), _, ft) => (n, ft, sg)
  | _ => []

def Ty.fixed (k : Nat) (e : Ty) : Ty := .struct (.fixed k e.key) (Layout.fixedRec ((List.range k).map fun i => (.obj i, e)))

def Ty.fixed? : Ty → Option (Nat × Ty)
  | .struct (.fixed k key) r => do
    let (_, e) :: _ := r.fields | none
    guard (r.lean == .array && r.order == .c none && r.params.isEmpty && k == r.fields.length && key == e.key)
    guard (r.fields.zipIdx.all fun ((s, t), i) => s == .obj i && t.sameStorage e)
    return (k, e)
  | _ => none

inductive Ty.ArrPlace where
  | ptr
  | contig
  | planar
  | strided (k : Nat)
  | fixed (k : Nat)
  deriving BEq, Repr, Inhabited

def Ty.elemPlace (e : Ty) : Ty.ArrPlace :=
  if e.ptrElem then .ptr else if e.strided then .strided e.leaves.length else if e.planar then .planar else .contig

def Ty.ArrPlace.supports : Ty.ArrPlace → AOp → Bool
  | .ptr, o => !(o matches .getBor! | .append | .reverse | .shrink | .small _)
  | .contig, o | .planar, o => !(o matches .ugetBor | .getBor | .getBor! | .small _)
  | .strided _, _ => true
  | .fixed _, o => o matches .get! | .get | .uget | .ugetBor | .getBor | .getBor! | .set! | .set | .uset | .swap | .swapIfInBounds

def Ty.arrPlace? : Ty → Option (Ty.ArrPlace × Ty)
  | .arr e => some (e.elemPlace, e)
  | t@(.struct ..) => t.fixed?.map fun (k, e) => (.fixed k, e)
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .adt _ | .sum _ | .u128 => none

def Ty.layoutOn? (d : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (t : Ty) (fuel := adts.size + 1) : Option (Nat × Nat) :=
  t.layoutWith d fun n => match fuel with
    | 0 => none
    | fuel + 1 => do
      let a ← adts[n]?
      let cs ← a.vals.mapM fun fs => fs.mapM fun f => f.layoutOn? d adts fuel
      let p := Gear.Layout.tagged (.scalar (d.prim 8)) (cs.map fun ls => let (size, align) := Ty.cStruct ls; { offsets := [], size, align })
      pure (p.size, p.align)
termination_by fuel

def Ty.layout? (adts : Std.HashMap Ty.Key AdtInfo) (t : Ty) (fuel := adts.size + 1) : Option (Nat × Nat) := t.layoutOn? .lp64 adts fuel

def Ty.placedOn? (d : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) : Ty → Option (Gear.Layout.Order × List Gear.Layout.Field × Gear.Layout.Placed)
  | .struct _ r => do
    let ls ← r.fields.mapM fun f => f.2.layoutOn? d adts
    let (o, ms) := r.members ls
    pure (o, ms, Gear.Layout.place o ms)
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .adt _ | .sum _ | .u128 => none

def Ty.size? (adts : Std.HashMap Ty.Key AdtInfo) (t : Ty) : Option Nat := (t.layout? adts).map (·.1)

def Ty.byValueMax : Nat := 128

def Ty.fixedOk (adts : Std.HashMap Ty.Key AdtInfo) (k : Nat) (e : Ty) : Bool :=
  0 < k && !e.holdsRef adts && match e.size? adts with | some s => 0 < s && k * s ≤ Ty.byValueMax | none => false

end Hpl
