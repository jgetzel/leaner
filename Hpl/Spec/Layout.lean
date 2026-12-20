module

public import Hpl.Spec.Simd
public import Hpl.Front.IR.Array
public import Hpl.Front.IR.Decl

public section

set_option autoImplicit false

namespace Hpl.Layout

def Byte (t : Ty) : Prop := t = .bool ∨ t = .u8

def Same (a b : Ty) : Prop := a = b ∨ (Byte a ∧ Byte b)

def Has (Γ : Var → Option Ty) (x : Var) (t : Ty) : Prop := ∃ u, Γ x = some u ∧ Same u t

def HasAll (Γ : Var → Option Ty) (xs : List Var) (ts : List Ty) : Prop := xs.length = ts.length ∧ ∀ q ∈ xs.zip ts, Has Γ q.1 q.2

def Struct (t : Ty) : Prop := ∃ n r, t = .struct n r

def Loose (t : Ty) : Prop := t = .obj ∨ t = .int ∨ t = .u128 ∨ (∃ e, t = .arr e) ∨ (∃ n, t = .adt n) ∨ ∃ n, t = .sum n

def CtorAt (A : Ty.Key → Option AdtInfo) (t : Ty) (c s u ss : Nat) : Prop :=
  t = .obj ∨ ∃ n a, t = .adt n ∧ A n = some a ∧ ∃ k ∈ a.ctors, k.cidx = c ∧ k.place.1 = ⟨s, u, ss⟩

def ProjAt (A : Ty.Key → Option AdtInfo) (Γ : Var → Option Ty) (i : Nat) (y : Var) (t : Ty) : Prop :=
  (Γ y = some .obj ∧ Same .obj t) ∨
    ∃ n a, Γ y = some (.adt n) ∧ A n = some a ∧ ∃ k ∈ a.ctors, ∃ f ∈ k.placed, f.ours = .obj i ∧ Same f.ty t

def LeanObj (t : Ty) : Prop := t = .obj ∨ t.isCell = true ∨ ∃ e, t = .arr e ∧ e.ptrElem = true

def Obj (Γ : Var → Option Ty) (x : Var) : Prop := ∃ u, Γ x = some u ∧ u.isObj = true

def RetFits (r t : Ty) : Prop := (r = .obj ∧ LeanObj t) ∨ Same r t

def ArgFits (Γ : Var → Option Ty) (x : Var) (p : ExtParam) : Prop :=
  p.erased = true ∨ (p.ty = .obj ∧ ∃ u, Γ x = some u ∧ LeanObj u) ∨ Has Γ x p.ty

def passed (xs : List Var) (ps : List ExtParam) : List (Var × ExtParam) := (xs.zip ps).filter fun q => !q.2.erased

def CffiArgs (Γ : Var → Option Ty) (cargs : List CArg) (xs : List Var) (ps : List ExtParam) : Prop :=
  ∀ (i : Nat) (x : Var) (p : ExtParam), (passed xs ps)[i]? = some (x, p) → Has Γ x (CArg.want p.ty cargs[i]?)

def CopyFits (Γ : Var → Option Ty) (t : Ty) (xs : List Var) (ps : List ExtParam) : Prop :=
  ∃ (a : Var) (p : ExtParam), (passed xs ps).getLast? = some (a, p) ∧ (∃ e, t = .arr e) ∧ Has Γ a t

def SimdFits (Γ : Var → Option Ty) (t : Ty) (f : Lean.Name) (xs : List Var) (e : ExtFn) : Prop :=
  ∃ si vt n r, Simd.info? f = some si ∧
    (if si.kind.vecRes then some t else (si.kind.vecArgs.findSome? (xs[·]?)).bind Γ) = some vt ∧
    vt = .struct n r ∧ Simd.vecTy? f = some n ∧
    (∀ (i : Nat) (x : Var) (p : ExtParam), xs[i]? = some x → e.params[i]? = some p → Has Γ x (if i ∈ si.kind.vecArgs then vt else p.ty)) ∧
    (si.kind.vecRes = true ∨ RetFits e.ret t)

inductive Plain : ExtKind → Prop
  | standard {c} : Plain (.standard c)
  | inline {p} : Plain (.inline p)
  | lean {s} : Plain (.lean s)
  | const {s g} : Plain (.const s g)
  | static {s e vs} : Plain (.static s e vs)

def SlotFits (Γ : Var → Option Ty) : Slot × Operand → Prop
  | (.obj _, y) => Obj Γ y.var
  | (.usize _, y) => Has Γ y.var .usize
  | (.scalar _ _ st, y) => Has Γ y.var st

def AopLaid (Γ : Var → Option Ty) (op : AOp) (el : Ty) (xs : List Var) (t : Ty) : Prop :=
  ∃ a, (match op.arrayArg with
      | some i => ∃ y, xs[i]? = some y ∧ Γ y = some a
      | none => a = .arr el) ∧
    ((∃ place, a.arrPlace? = some (place, el) ∧ place.supports op = true) ∨
      (a = .obj ∧ (∃ m, op = .small m) ∧ (el = .obj ∨ el.strided = true))) ∧
    HasAll Γ xs (op.argTys el a) ∧ Same (op.resAt el a) t

inductive Word : Ty → Prop
  | bool : Word .bool
  | u8 : Word .u8
  | u16 : Word .u16
  | u32 : Word .u32
  | u64 : Word .u64
  | usize : Word .usize

inductive WideBin : WideOp → Prop
  | add : WideBin .add
  | mul : WideBin .mul
  | sub : WideBin .sub
  | div : WideBin .div
  | mod : WideBin .mod
  | shr : WideBin .shr
  | shl : WideBin .shl

inductive WideCmp : WideOp → Prop
  | lt : WideCmp .lt
  | le : WideCmp .le
  | eq : WideCmp .eq

inductive WideLaid (Γ : Var → Option Ty) : Ty → WideOp → List Var → Prop
  | bin {t op a b} : WideBin op → Has Γ a .u128 → Has Γ b .u128 → Same .u128 t → WideLaid Γ t op [a, b]
  | cmp {t op a b} : WideCmp op → Has Γ a .u128 → Has Γ b .u128 → Same .bool t → WideLaid Γ t op [a, b]
  | const {t n} : Same .u128 t → WideLaid Γ t (.const n) []
  | ofWord {t a u} : Γ a = some u → Word u → Same .u128 t → WideLaid Γ t .ofWord [a]
  | toWord {t ty a} : Has Γ a .u128 → Same ty t → WideLaid Γ t (.toWord ty) [a]

def ByValue (A : Ty.Key → Option AdtInfo) (n : Ty.Key) (c : Nat) : Option (List Ty) := (A n).bind (·.vals[c]?)

inductive ExprLaid (D : Lean.Name → Option Decl) (X : Lean.Name → Option ExtFn) (A : Ty.Key → Option AdtInfo) (Γ : Var → Option Ty) :
    Ty → Expr → Prop
  | var {t y} : Has Γ y.var t → ExprLaid D X A Γ t (.var y)
  | call {t f xs d} : D f = some d → HasAll Γ (xs.map (·.var)) (d.params.map (·.2.lay)) → Same d.ret.lay t →
      ExprLaid D X A Γ t (.call f xs)
  | primOwn {t f xs e} : X f = some e → (e.int = true ∨ hplOwn f = true) →
      ExprLaid D X A Γ t (.prim f xs)
  | primHpl {t f xs e s ps r} : X f = some e → e.int = false → hplOwn f = false → e.kind = .hpl s ps r →
      HasAll Γ (xs.map (·.var)) ps → Same r t → ExprLaid D X A Γ t (.prim f xs)
  | primCffi {t f xs e s g cargs cret nl} : X f = some e → e.int = false → hplOwn f = false → e.kind = .cffi s g cargs cret nl →
      CffiArgs Γ cargs (xs.map (·.var)) e.params → Same (cret.layout cargs t) t → ExprLaid D X A Γ t (.prim f xs)
  | primPlain {t f xs e} : X f = some e → e.int = false → hplOwn f = false → Plain e.kind →
      (∀ q ∈ (xs.map (·.var)).zip e.params, ArgFits Γ q.1 q.2) → RetFits e.ret t → ExprLaid D X A Γ t (.prim f xs)
  | primCopy {t f xs e} : X f = some e → e.int = false → hplOwn f = false → Plain e.kind → copyPrim f = true →
      CopyFits Γ t (xs.map (·.var)) e.params → ExprLaid D X A Γ t (.prim f xs)
  | primSimd {t f xs e} : X f = some e → e.int = false → hplOwn f = false → Plain e.kind →
      SimdFits Γ t f (xs.map (·.var)) e → ExprLaid D X A Γ t (.prim f xs)
  | arith {t op a b w} : (w = .int ∨ w = .usize) → Has Γ a.var w → Has Γ b.var w →
      Same (if op ∈ [.lt, .le, .eq] then .bool else w) t → ExprLaid D X A Γ t (.arith op a b)
  | conv {t c y} : c.mode = .copy → Has Γ y.var c.src → Same c.dst t → ExprLaid D X A Γ t (.conv c y)
  | natCmp {t op x y sr} : Same .bool t → ExprLaid D X A Γ t (.natCmp op x y sr)
  | mkStruct {ys n r} : HasAll Γ (ys.map (·.var)) (r.fields.map (·.2)) → ExprLaid D X A Γ (.struct n r) (.mk ys)
  | fieldStruct {t i y n r l ft} : Γ y.var = some (.struct n r) → r.fields[i]? = some (l, ft) → Same ft t →
      ExprLaid D X A Γ t (.field i y)
  | projObj {t i y} : ProjAt A Γ i y.var t → ExprLaid D X A Γ t (.proj (.obj i) y)
  | projUsize {t i y} : Same .usize t → ExprLaid D X A Γ t (.proj (.usize i) y)
  | projScalar {t w o st y} : Same st t → ExprLaid D X A Γ t (.proj (.scalar w o st) y)
  | litBool {t b} : Same .bool t → ExprLaid D X A Γ t (.lit (.bool b))
  | litInt {t lt n} : lt ≠ .f64 → lt ≠ .f32 → ¬ Struct lt → Same lt t → ExprLaid D X A Γ t (.lit (.int lt n))
  | litF64 {t b} : Same .f64 t → ExprLaid D X A Γ t (.lit (.f64 b))
  | litF32 {t b} : Same .f32 t → ExprLaid D X A Γ t (.lit (.f32 b))
  | pap {t g s n ys} : (∀ y ∈ ys, Obj Γ y.var) → Same .obj t → ExprLaid D X A Γ t (.pap g s n ys)
  | ap {t f ys} : Obj Γ f.var → (∀ y ∈ ys, Obj Γ y.var) → Same .obj t → ExprLaid D X A Γ t (.ap f ys)
  | litNat {t n} : t.isObj = true → ExprLaid D X A Γ t (.lit (.nat n))
  | litErased {t} : t.isObj = true → ExprLaid D X A Γ t (.lit .erased)
  | litStr {t s} : Same .obj t → ExprLaid D X A Γ t (.lit (.str s))
  | litBoxed {t bt b} : Same .obj t → ExprLaid D X A Γ t (.lit (.boxed bt b))
  | litStatic {t s} : Same .obj t → ExprLaid D X A Γ t (.lit (.static s))
  | ctor {t c s u ss fs} : CtorAt A t c s u ss → (∀ q ∈ fs, SlotFits Γ q) → ExprLaid D X A Γ t (.ctor c s u ss fs)
  | boxReuse {t c x o} : c.mode = .reuse o → c.src ≠ .obj → c.dst = .obj → Has Γ x.var c.src → Obj Γ o.var → Same .obj t → ExprLaid D X A Γ t (.conv c x)
  | vmk {c xs n ts} : ByValue A n c = some ts → HasAll Γ (xs.map (·.var)) ts → ExprLaid D X A Γ (.sum n) (.vmk c xs)
  | vfield {t c i x n ts ft} : Γ x.var = some (.sum n) → ByValue A n c = some ts → ts[i]? = some ft → Same ft t →
      ExprLaid D X A Γ t (.vfield c i x)
  | aop {t op el xs} : AopLaid Γ op el (xs.map (·.var)) t → ExprLaid D X A Γ t (.op (.arr op el) xs)
  | late {t o xs} : ExprLaid D X A Γ t (.op (.late o) xs)
  | fuse {t o xs} : ExprLaid D X A Γ t (.op (.fuse o) xs)
  | lb {t o xs} : ExprLaid D X A Γ t (.op (.lb o) xs)
  | drop {t o xs} : ExprLaid D X A Γ t (.op (.drop o) xs)
  | cat {t o xs} : ExprLaid D X A Γ t (.op (.cat o) xs)
  | excl {t o xs} : ExprLaid D X A Γ t (.op (.excl o) xs)
  | clo {t o xs} : (∀ i, o = .get i → t.isObj = true) → ExprLaid D X A Γ t (.op (.clo o) xs)
  | reset {t n x ms} : Obj Γ x.var → Same .obj t → ExprLaid D X A Γ t (.reset n x ms)
  | reuse {t tok c s u ss st fs} : Obj Γ tok.var → CtorAt A t c s u ss → (∀ q ∈ fs, SlotFits Γ q) →
      ExprLaid D X A Γ t (.reuse tok c s u ss st fs)
  | wide {t op xs} : WideLaid Γ t op (xs.map (·.var)) → ExprLaid D X A Γ t (.wide op xs)

abbrev Jps := JoinId → Option (List (Var × Place.TL))

def Jps.bind (J : Jps) (j : JoinId) (ps : List (Var × Place.TL)) : Jps := fun i => if i = j then some ps else J i

inductive CodeLaid (D : Lean.Name → Option Decl) (X : Lean.Name → Option ExtFn) (A : Ty.Key → Option AdtInfo) (Γ : Var → Option Ty)
    (ret : Ty) : Jps → Code → Prop
  | «let» {J x t ct e k} : ExprLaid D X A Γ t.lay e → CodeLaid D X A Γ ret J k → CodeLaid D X A Γ ret J (.let x t ct e k)
  | jp {J j ps jc b k} : CodeLaid D X A Γ ret (J.bind j ps) b → CodeLaid D X A Γ ret (J.bind j ps) k → CodeLaid D X A Γ ret J (.jp j ps jc b k)
  | jmp {J j xs ps} : J j = some ps → HasAll Γ (xs.map (·.var)) (ps.map (·.2.lay)) → CodeLaid D X A Γ ret J (.jmp j xs)
  | cases {J x alts d} : (∀ a ∈ alts, CodeLaid D X A Γ ret J a.2) → (∀ c ∈ d, CodeLaid D X A Γ ret J c) →
      CodeLaid D X A Γ ret J (.cases x alts d)
  | ret {J x} : Has Γ x.var ret → CodeLaid D X A Γ ret J (.ret x)
  | unreachable {J} : CodeLaid D X A Γ ret J .unreachable
  | inc {J x n k} : CodeLaid D X A Γ ret J k → CodeLaid D X A Γ ret J (.inc x n k)
  | dec {J x k} : CodeLaid D X A Γ ret J k → CodeLaid D X A Γ ret J (.dec x k)

def layOf (d : Decl) (x : Var) : Option Ty := ((Decl.binders d).lookup x).map (·.lay)

structure DeclLaid (D : Lean.Name → Option Decl) (X : Lean.Name → Option ExtFn) (A : Ty.Key → Option AdtInfo) (d : Decl) : Prop where
  one : ∀ x tl tl', (x, tl) ∈ Decl.binders d → (x, tl') ∈ Decl.binders d → tl.lay = tl'.lay
  body : CodeLaid D X A (layOf d) d.ret.lay (fun _ => none) d.body

def declOf (P : Program) (f : Lean.Name) : Option Decl := P.decl? f

def extOf (P : Program) (f : Lean.Name) : Option ExtFn := P.ext? f

def adtOf (P : Program) (n : Ty.Key) : Option AdtInfo := P.adt? n

def ProgramLaid (P : Program) : Prop := ∀ d, d ∈ P.decls → DeclLaid (declOf P) (extOf P) (adtOf P) d

end Hpl.Layout
