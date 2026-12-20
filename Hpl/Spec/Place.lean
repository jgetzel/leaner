module

public import Hpl.Sem.Interp
public import Hpl.Sem.Interp.Heap

public section

set_option autoImplicit false

namespace Hpl.Place
open Hpl Hpl.Interp Hpl.Interp.Heap

structure Types where
  data : List LData
  datas : Ty.Datas := {}
  adts : List AdtInfo := []
  of : Ty.Key → Option LTy := fun _ => none
  insts : List LTy := []
  fns : List (Lean.Name × List TL) := []
  sigs : List (Lean.Name × List Nat × List LTy × LTy) := []

def binder (P : Program) (f : Lean.Name) (x : Var) : Option TL :=
  (P.decls.find? (·.name == f)).bind fun d => (Decl.binders d).lookup x

def result (P : Program) (f : Lean.Name) : Option TL := (P.decls.find? (·.name == f)).map (·.ret)

inductive Step where
  | field (c i : Nat)
  | elem
  | capture (f : Lean.Name) (i : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

abbrev Walk := List Step

def Types.held (G : Types) (f : Lean.Name) (i : Nat) : Option TL := (G.fns.lookup f).bind (·[i]?)

def Types.sig (G : Types) (g : Lean.Name) : Option (List Nat × List LTy × LTy) := G.sigs.lookup g

def sigOf (G : Types) (P : Program) (g : Lean.Name) : Option (List Nat × List LTy × LTy) :=
  match P.decls.find? (·.name == g) with
  | some d => some (d.tvars, d.params.map (·.2.ty), d.ret.ty)
  | none => G.sig g

def Types.find (G : Types) (n : String) : Option LData := G.data.find? (·.name == n)

def Types.ctors (G : Types) : LTy → List (List LField)
  | .data n as => ((G.find n).map fun d => d.ctors.map (·.map fun f => { f with ty := f.ty.inst as })).getD []
  | .scalar | .leaf | .var .. | .array _ | .fn .. | .lam .. | .any | .never => []

def Types.fieldTy (G : Types) (t : LTy) (c i : Nat) : Option LField := ((G.ctors t)[c]?).bind (·[i]?)

def Types.step (G : Types) : LTy → Step → Option LTy
  | t@(.data ..), .field c i => (G.fieldTy t c i).map (·.ty)
  | .array e, .elem => some e
  | .fn .., .capture f i => (G.held f i).map (·.ty)
  | _, _ => none

def Types.walk (G : Types) (t : LTy) (w : Walk) : Option LTy := w.foldlM G.step t

def LTy.kids : LTy → List LTy
  | .var _ as | .data _ as => as
  | .array e => [e]
  | .fn ps r => ps ++ [r]
  | .lam _ b => [b]
  | .scalar | .leaf | .any | .never => []

def Types.lab (G : Types) : LTy → Nat
  | .scalar => 0
  | .leaf => 1
  | .var .. => 2
  | .array _ => 3
  | .fn .. => 4
  | .lam .. => 5
  | .any => 6
  | .never => 7
  | .data n _ => 8 + G.data.findIdx (·.name == n)

mutual
inductive Types.Emb (G : Types) : LTy → LTy → Prop
  | dive {a b c : LTy} : c ∈ b.kids → Types.Emb G a c → Types.Emb G a b
  | node {a b : LTy} : G.lab a = G.lab b → Types.EmbL G a.kids b.kids → Types.Emb G a b
inductive Types.EmbL (G : Types) : List LTy → List LTy → Prop
  | nil {bs : List LTy} : Types.EmbL G [] bs
  | skip {as : List LTy} {b : LTy} {bs : List LTy} : Types.EmbL G as bs → Types.EmbL G as (b :: bs)
  | cons {a b : LTy} {as bs : List LTy} : Types.Emb G a b → Types.EmbL G as bs → Types.EmbL G (a :: as) (b :: bs)
end

def LTy.name? : LTy → Option String
  | .data n _ => some n
  | _ => none

def LTy.widen : LTy → LTy
  | .data n _ => .data n []
  | t => t

inductive Mark where
  | plain
  | loop
  | wide
  deriving DecidableEq, Hashable, Repr, Inhabited

def Mark.join : Mark → Mark → Mark
  | .wide, _ => .wide
  | _, .wide => .wide
  | .loop, _ => .loop
  | _, .loop => .loop
  | .plain, .plain => .plain

def Mark.ty (m : Mark) (u : LTy) : LTy := if m = .wide then u.widen else u

structure Place where
  root : Mark := .plain
  steps : List (Step × Mark) := []
  deriving DecidableEq, Hashable, Repr, Inhabited

def Types.vstep (G : Types) (wild : Bool) (a : LTy) (s : Step) : Option LTy :=
  if wild = true ∧ a = .any then some .any else G.step a s

def Place.tysFrom (G : Types) : Bool → LTy → List (Step × Mark) → List LTy
  | _, t, [] => [t]
  | wild, t, (s, m) :: r =>
    t :: (match G.vstep wild t s with
      | some u => Place.tysFrom G (wild || m == .wide) (m.ty u) r
      | none => [])

def Place.tys (G : Types) (t : LTy) (π : Place) : List LTy := Place.tysFrom G (π.root == .wide) (π.root.ty t) π.steps

def Place.wildFrom (π : Place) : Option Nat :=
  if π.root = .wide then some 0 else (π.steps.findIdx? (·.2 == .wide)).map (· + 1)

def Place.cut (π : Place) (m : Mark) : Nat → Place
  | 0 => { root := π.root.join m }
  | k + 1 => { π with steps := π.steps.take k ++ ((π.steps.drop k).take 1).map fun p => (p.1, p.2.join m) }

open Classical in
noncomputable def Types.widenAt (G : Types) (ts : List LTy) : LTy → Option Nat
  | u@(.data n _) => ts.findIdx? fun a => a.name? == some n && decide (G.Emb a u)
  | _ => none

noncomputable def Place.snoc (G : Types) (t : LTy) (π : Place) (s : Step) : Option Place :=
  let ts := π.tys G t
  let w0 := π.wildFrom.getD 0
  (ts.getLast?.bind (G.vstep π.wildFrom.isSome · s)).map fun u =>
    match (ts.drop w0).findIdx? (· == u) with
    | some k => π.cut .loop (w0 + k)
    | none =>
      match G.widenAt ts u with
      | some j => π.cut .wide j
      | none => { π with steps := π.steps ++ [(s, .plain)] }

noncomputable def summary (G : Types) (t : LTy) (w : Walk) : Option Place := w.foldlM (Place.snoc G t) {}

inductive Level where
  | borrowed
  | owned
  | exclusive
  deriving DecidableEq, Repr, Inhabited

def Level.rank : Level → Nat
  | .borrowed => 0
  | .owned => 1
  | .exclusive => 2

instance : LE Level := ⟨fun a b => a.rank ≤ b.rank⟩

instance (a b : Level) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

inductive Edge where
  | same
  | child (s : Step)
  | part (s : Step)
  deriving DecidableEq, Repr

inductive Use where
  | read
  | own
  | write
  deriving DecidableEq, Repr

structure PrimSum where
  uses : List Use := []
  flows : List (Nat × Edge) := []
  counted : Bool := true

structure Cfg where
  fixed : Lean.Name → Bool := fun _ => false
  projOwn : Bool := false
  uniq : Lean.Name → Var → Bool := fun _ _ => false
  lend : Lean.Name → Var → Bool := fun _ _ => false
  prim : Lean.Name → PrimSum := fun _ => {}
  op : HplOp → PrimSum := fun _ => {}

def PrimSum.edges {α : Type} (s : PrimSum) (ys : List α) : List (α × Edge) := s.flows.filterMap fun p => ys[p.1]?.map (·, p.2)

def PrimSum.reads (s : PrimSum) (ys : List Var) : List Var :=
  s.flows.filterMap fun p =>
    match p.2 with
    | .same | .child _ => ys[p.1]?
    | .part _ => none

def PrimSum.seeds (s : PrimSum) (ys : List Var) : List (Var × Level) :=
  (ys.zip s.uses).filterMap fun p =>
    match p.2 with
    | .own => some (p.1, .owned)
    | .write => some (p.1, .exclusive)
    | .read => none

def aopSum (op : AOp) (holds : Bool) : PrimSum :=
  let st : Use := if holds then .own else .read
  match op with
  | .get | .uget | .getBor | .ugetBor => { uses := [.read], flows := [(0, .child .elem)] }
  | .get! | .getBor! => { uses := [.read, .read], flows := [(1, .child .elem)] }
  | .set! | .set | .uset => { uses := [.write, .read, st], flows := [(0, .same), (2, .part .elem)] }
  | .push => { uses := [.write, st], flows := [(0, .same), (1, .part .elem)] }
  | .pop | .swap | .swapIfInBounds | .reverse | .shrink | .append => { uses := [.write], flows := [(0, .same)] }
  | .replicate => { uses := [.read, st], flows := [(1, .part .elem)] }
  | .size | .usize | .mkEmpty | .extract | .small _ => {}

def structCtor : Ty → Nat
  | .struct _ r => r.cidx
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .adt _ | .sum _ | .u128 => 0

def elemLay : Ty → Ty
  | .arr e => e
  | .struct _ { fields := fs, .. } => ((fs.head?).map (·.2)).getD .obj
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .adt _ | .sum _ | .u128 => .obj

def isData : LTy → Bool
  | .data .. => true
  | .scalar | .leaf | .var .. | .array _ | .fn .. | .lam .. | .any | .never => false

def isArray : LTy → Bool
  | .array _ => true
  | .scalar | .leaf | .var .. | .data .. | .fn .. | .lam .. | .any | .never => false

def sameCell : Slot → Slot → Bool
  | .obj i, .obj j | .usize i, .usize j => i == j
  | .scalar w o _, .scalar w' o' _ => w == w' && o == o'
  | .obj _, .usize _ | .obj _, .scalar .. | .usize _, .obj _ | .usize _, .scalar .. | .scalar .., .obj _ | .scalar .., .usize _ => false

def Types.fieldKey (G : Types) (tl : TL) (c i : Nat) : Option Ty.Lean := G.datas.field? tl.key c i

def Types.slotShape (G : Types) (ty : LTy) (lay : Ty) (c i : Nat) : Option (Slot × LTy × Ty) :=
  (G.fieldTy ty c i).bind fun f =>
    match lay with
    | .obj => some (f.lean, f.ty, .obj)
    | .adt m => (((G.adts.find? (·.name == m)).bind (·.ctors.find? (·.cidx == c))).bind (·.placed[i]?)).map fun af => (af.ours, f.ty, af.ty)
    | .struct _ r => if r.cidx == c then r.fields[i]?.map fun q => (.obj i, f.ty, q.2) else none
    | .sum m => (((G.adts.find? (·.name == m)).bind (·.vals[c]?)).bind (·[i]?)).map fun t => (.obj i, f.ty, t)
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .int | .arr _ | .u128 => none

def Types.fieldAt (G : Types) (tl : TL) (c : Nat) (sl : Slot) : Option Nat :=
  (List.range (((G.ctors tl.ty)[c]?).getD []).length).find? fun i => (G.slotShape tl.ty tl.lay c i).any (sameCell ·.1 sl)

def Types.projSteps (G : Types) (K : List (Var × Nat)) (y : Var) (tl : TL) (sl : Slot) : List Step :=
  ((List.range (G.ctors tl.ty).length).filter fun c => (K.lookup y).all (· == c)).filterMap fun c =>
    (G.fieldAt tl c sl).map (Step.field c ·)

def lookOp (look : Var → Option TL) (a : Operand) : Option TL :=
  (look a.var).map fun tl => match a.cast with
    | some t => { tl with ty := t }
    | none => tl

def opEdges (G : Types) (cfg : Cfg) (look : Var → Option TL) (K : List (Var × Nat)) (x : Var) : Expr → List (Operand × Edge)
  | .var y => [(y, .same)]
  | .conv c y =>
    match c.kind (((look x).map (·.key)).getD .anyTy) with
    | .box | .unbox | .rebox | .retag | .reshape => [(y, .same)]
    | .natBox | .natSmall => []
  | .proj sl y =>
    match lookOp look y with
    | some tl => (G.projSteps K y tl sl).map (y, .child ·)
    | none => []
  | .field i y =>
    match lookOp look y with
    | some tl => if isArray tl.ty then [(y, .child .elem)] else [(y, .child (.field (structCtor tl.lay) i))]
    | none => [(y, .child (.field 0 i))]
  | .vfield c i y => [(y, .child (.field c i))]
  | .ctor c _ _ _ fs | .reuse _ c _ _ _ _ fs =>
    match look x with
    | some tl => fs.filterMap fun p => (G.fieldAt tl c p.1).map fun i => (p.2, .part (.field c i))
    | none => []
  | .mk ys =>
    match look x with
    | some tl => if isArray tl.ty then ys.map (·, .part .elem) else ys.zipIdx.map fun p => (p.1, .part (.field (structCtor tl.lay) p.2))
    | none => ys.zipIdx.map fun p => (p.1, .part (.field 0 p.2))
  | .vmk c ys => ys.zipIdx.map fun p => (p.1, .part (.field c p.2))
  | .pap g _ _ ys => ys.zipIdx.map fun p => (p.1, .part (.capture g p.2))
  | .op (.arr op e) ys => (aopSum op e.holds).edges ys
  | .prim g ys => (cfg.prim g).edges ys
  | .op o ys => (cfg.op o).edges ys
  | .lit _ | .call .. | .ap .. | .arith .. | .natCmp .. | .reset .. | .wide .. => []

def edgesWith (G : Types) (cfg : Cfg) (look : Var → Option TL) (K : List (Var × Nat)) (x : Var) (e : Expr) : List (Var × Edge) :=
  (opEdges G cfg look K x e).map fun p => (p.1.var, p.2)

def edges (G : Types) (P : Program) (cfg : Cfg) (f : Lean.Name) (K : List (Var × Nat)) (x : Var) (e : Expr) : List (Var × Edge) :=
  edgesWith G cfg (binder P f) K x e

def typedWith (G : Types) (cfg : Cfg) (look : Var → Option TL) (K : List (Var × Nat)) (x : Var) (ct : Bool) (e : Expr) : List (Operand × Edge) :=
  if ct then [] else opEdges G cfg look K x e

def typed (G : Types) (P : Program) (cfg : Cfg) (f : Lean.Name) (K : List (Var × Nat)) (x : Var) (ct : Bool) (e : Expr) : List (Operand × Edge) :=
  typedWith G cfg (binder P f) K x ct e

def seeds (cfg : Cfg) (f : Lean.Name) : Expr → List (Var × Level)
  | .ctor _ _ _ _ fs => ((fs.map (·.2.var)).filter (!cfg.lend f ·)).map (·, .owned)
  | .reuse tok _ _ _ _ _ fs => (tok.var, .owned) :: ((fs.map (·.2.var)).filter (!cfg.lend f ·)).map (·, .owned)
  | .mk ys | .vmk _ ys | .pap _ _ _ ys => ys.map (·.var, .owned)
  | .ap c ys => (c :: ys).map (·.var, .owned)
  | .op (.arr op e) ys => (aopSum op e.holds).seeds (ys.map (·.var))
  | .prim g ys => (cfg.prim g).seeds (ys.map (·.var))
  | .op o ys => (cfg.op o).seeds (ys.map (·.var))
  | .reset _ y _ => [(y.var, .owned)]
  | .conv c _ => c.reuse?.toList.map (·.var, .owned)
  | .lit _ | .var _ | .call .. | .proj .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .wide .. => []

def reads (cfg : Cfg) (look : Var → Option TL) (x : Var) : Expr → List Var
  | .var y | .proj _ y | .field _ y | .vfield _ _ y => [y]
  | .conv c y =>
    match c.kind (((look x).map (·.key)).getD .anyTy) with
    | .box | .unbox | .rebox | .retag | .reshape => [y]
    | .natBox | .natSmall => []
  | .op (.arr op e) ys => (aopSum op e.holds).reads (ys.map (·.var))
  | .prim g ys => (cfg.prim g).reads (ys.map (·.var))
  | .op o ys => (cfg.op o).reads (ys.map (·.var))
  | .lit _ | .call .. | .ctor .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .vmk .. | .reset .. | .reuse .. | .wide .. => []

def sourced (cfg : Cfg) (look : Var → Option TL) (x : Var) (e : Expr) : Bool := (reads cfg look x e).isEmpty

def counted (cfg : Cfg) : Expr → Bool
  | .lit (.boxed ..) | .lit (.static ..) => false
  | .prim g _ => (cfg.prim g).counted
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.nat _) | .lit (.erased) | .lit (.str _) | .var .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => true
  | .op o _ => (cfg.op o).counted

def fact (x : Var) (K : List (Var × Nat)) : Expr → List (Var × Nat)
  | .ctor c _ _ _ _ | .reuse _ c _ _ _ _ _ | .vmk c _ => (x, c) :: K
  | .lit _ | .var _ | .call .. | .prim .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vfield .. | .op .. | .reset .. | .wide .. => K

inductive Occ : List (Var × Nat) → Code → List (Var × Nat) → Code → Prop
  | here {K : List (Var × Nat)} {c : Code} : Occ K c K c
  | let_ {K K' : List (Var × Nat)} {x : Var} {t : TL} {ct : Bool} {e : Expr} {k c' : Code} : Occ (fact x K e) k K' c' → Occ K (.let x t ct e k) K' c'
  | jpb {K K' : List (Var × Nat)} {j : JoinId} {ps : List (Var × TL)} {jc : JpContract} {b k c' : Code} : Occ K b K' c' → Occ K (.jp j ps jc b k) K' c'
  | jpk {K K' : List (Var × Nat)} {j : JoinId} {ps : List (Var × TL)} {jc : JpContract} {b k c' : Code} : Occ K k K' c' → Occ K (.jp j ps jc b k) K' c'
  | alt {K K' : List (Var × Nat)} {x : Operand} {alts : List (Nat × Code)} {d : Option Code} {a : Nat × Code} {c' : Code} :
      a ∈ alts → Occ ((x.var, a.1) :: K) a.2 K' c' → Occ K (.cases x alts d) K' c'
  | dflt {K K' : List (Var × Nat)} {x : Operand} {alts : List (Nat × Code)} {c c' : Code} : Occ K c K' c' → Occ K (.cases x alts (some c)) K' c'
  | inc {K K' : List (Var × Nat)} {x : Var} {n : Nat} {k c' : Code} : Occ K k K' c' → Occ K (.inc x n k) K' c'
  | dec {K K' : List (Var × Nat)} {x : Var} {k c' : Code} : Occ K k K' c' → Occ K (.dec x k) K' c'

def Binds (P : Program) (f : Lean.Name) (K : List (Var × Nat)) (x : Var) (ct : Bool) (e : Expr) : Prop :=
  ∃ d t k, d ∈ P.decls ∧ d.name = f ∧ Occ [] d.body K (.let x t ct e k)

def Lets (P : Program) (f : Lean.Name) (K : List (Var × Nat)) (x : Var) (e : Expr) : Prop := ∃ ct, Binds P f K x ct e

def JumpsOp (P : Program) (f : Lean.Name) (q : Var) (a : Operand) : Prop :=
  ∃ d j ps jc b k K K' ys, d ∈ P.decls ∧ d.name = f ∧ Occ [] d.body K (.jp j ps jc b k) ∧ (Occ K k K' (.jmp j ys) ∨ Occ K b K' (.jmp j ys)) ∧ (q, a) ∈ (ps.map (·.1)).zip ys

def Jumps (P : Program) (f : Lean.Name) (q y : Var) : Prop := ∃ a, JumpsOp P f q a ∧ a.var = y

def RetsOp (P : Program) (f : Lean.Name) (a : Operand) : Prop := ∃ d K, d ∈ P.decls ∧ d.name = f ∧ Occ [] d.body K (.ret a)

def Rets (P : Program) (f : Lean.Name) (r : Var) : Prop := ∃ a, RetsOp P f a ∧ a.var = r

def Param (P : Program) (g : Lean.Name) (i : Nat) (q : Var) : Prop := ∃ d t, d ∈ P.decls ∧ d.name = g ∧ d.params[i]? = some (q, t)

def Borrowed (P : Program) (g : Lean.Name) (q : Var) : Prop := ∃ d, d ∈ P.decls ∧ d.name = g ∧ q ∈ d.borrowed

def Lent (P : Program) (g : Lean.Name) (q : Var) : Prop := ∃ d, d ∈ P.decls ∧ d.name = g ∧ q ∈ d.lent

def ExtBorrows (P : Program) (g : Lean.Name) (i : Nat) : Prop :=
  ∃ e p, e ∈ P.exts ∧ e.name = g ∧ e.params[i]? = some p ∧ p.borrow = true

def CallsOp (P : Program) (f g : Lean.Name) (i : Nat) (a : Operand) : Prop := ∃ K x ys, Lets P f K x (.call g ys) ∧ ys[i]? = some a

def Calls (P : Program) (f g : Lean.Name) (i : Nat) (y : Var) : Prop := ∃ a, CallsOp P f g i a ∧ a.var = y

def TailCalls (P : Program) (f g : Lean.Name) (i : Nat) (y : Var) : Prop :=
  ∃ d K x t ct ys r, d ∈ P.decls ∧ d.name = f ∧ Occ [] d.body K (.let x t ct (.call g ys) (.ret r)) ∧ r.var = x ∧ (ys.map (·.var))[i]? = some y

def Applied (P : Program) (f : Lean.Name) (c : Var) : Prop := ∃ K x a ys, Lets P f K x (.ap a ys) ∧ a.var = c

inductive Subj where
  | var (f : Lean.Name) (x : Var)
  | res (f : Lean.Name)

def subj (P : Program) : Subj → Option LTy
  | .var f x => (binder P f x).map (·.ty)
  | .res f => (result P f).map (·.ty)

mutual
inductive Dem (G : Types) (P : Program) (cfg : Cfg) : Subj → Walk → Level → Prop
  | weaken {s : Subj} {w : Walk} : Dem G P cfg s w .exclusive → Dem G P cfg s w .owned
  | pre {s : Subj} {w : Walk} {st : Step} : Dem G P cfg s (w ++ [st]) .exclusive → Dem G P cfg s w .exclusive
  | sum {s : Subj} {w w' : Walk} {l : Level} {t : LTy} {π : Place} : Dem G P cfg s w l → subj P s = some t →
      summary G t w = some π → summary G t w' = some π → Dem G P cfg s w' l
  | seed {f : Lean.Name} {K : List (Var × Nat)} {x y : Var} {e : Expr} {l : Level} : Lets P f K x e → (y, l) ∈ seeds cfg f e →
      Dem G P cfg (.var f y) [] l
  | same {f : Lean.Name} {K : List (Var × Nat)} {x y : Var} {e : Expr} {w : Walk} {l : Level} : Lets P f K x e →
      (y, Edge.same) ∈ edges G P cfg f K x e → Dem G P cfg (.var f x) w l → Dem G P cfg (.var f y) w l
  | child {f : Lean.Name} {K : List (Var × Nat)} {x y : Var} {e : Expr} {st : Step} {w : Walk} {l : Level} : Lets P f K x e →
      (y, Edge.child st) ∈ edges G P cfg f K x e → Dem G P cfg (.var f x) w l → Dem G P cfg (.var f y) (st :: w) l
  | part {f : Lean.Name} {K : List (Var × Nat)} {x y : Var} {e : Expr} {st : Step} {w : Walk} {l : Level} : Lets P f K x e →
      (y, Edge.part st) ∈ edges G P cfg f K x e → Dem G P cfg (.var f x) (st :: w) l → Dem G P cfg (.var f y) w l
  | derived {f : Lean.Name} {K : List (Var × Nat)} {x y : Var} {e : Expr} {w : Walk} : Lets P f K x e → y ∈ reads cfg (binder P f) x e →
      (∀ ed, (y, ed) ∉ edges G P cfg f K x e) → (cfg.projOwn = true ∨ cfg.uniq f y = true) → Dem G P cfg (.var f x) w .owned →
      Dem G P cfg (.var f y) [] .owned
  | jump {f : Lean.Name} {q y : Var} {w : Walk} {l : Level} : Jumps P f q y → Dem G P cfg (.var f q) w l → Dem G P cfg (.var f y) w l
  | jumpHeld {f : Lean.Name} {q y : Var} : Jumps P f q y → Held G P cfg f y → Dem G P cfg (.var f q) [] .owned
  | ret {f : Lean.Name} {r : Var} : Rets P f r → Dem G P cfg (.var f r) [] .owned
  | retRes {f : Lean.Name} {r : Var} {w : Walk} {l : Level} : Rets P f r → Dem G P cfg (.res f) w l → Dem G P cfg (.var f r) w l
  | callRes {f g : Lean.Name} {K : List (Var × Nat)} {x : Var} {ys : List Operand} {w : Walk} {l : Level} : Lets P f K x (.call g ys) →
      Dem G P cfg (.var f x) w l → Dem G P cfg (.res g) w l
  | callOut {f g : Lean.Name} {i : Nat} {y : Var} : Calls P f g i y → (∀ d, d ∈ P.decls → d.name ≠ g) → ¬ ExtBorrows P g i →
      Dem G P cfg (.var f y) [] .owned
  | callFixed {f g : Lean.Name} {i : Nat} {y q : Var} : Calls P f g i y → Param P g i q → cfg.fixed g = true → ¬ Borrowed P g q →
      Dem G P cfg (.var f y) [] .owned
  | callOwned {f g : Lean.Name} {i : Nat} {y q : Var} : Calls P f g i y → Param P g i q → cfg.fixed g = false →
      Dem G P cfg (.var g q) [] .owned → Dem G P cfg (.var f y) [] .owned
  | callBelow {f g : Lean.Name} {i : Nat} {y q : Var} {w : Walk} : Calls P f g i y → Param P g i q → cfg.fixed g = false →
      (cfg.projOwn = true ∨ cfg.uniq g q = true) → Dem G P cfg (.var g q) w .owned → Dem G P cfg (.var f y) [] .owned
  | callPass {f g : Lean.Name} {i : Nat} {y q : Var} {w : Walk} {l : Level} : Calls P f g i y → Param P g i q →
      (cfg.fixed g = false ∨ ¬ Borrowed P g q) → Dem G P cfg (.var g q) w l → (w ≠ [] ∨ l = .exclusive) → Dem G P cfg (.var f y) w l
  | tail {f g : Lean.Name} {i : Nat} {y q : Var} : TailCalls P f g i y → Param P g i q → cfg.fixed g = false → ¬ Lent P g q →
      Held G P cfg f y → Dem G P cfg (.var g q) [] .owned
  | applied {f g : Lean.Name} {c q : Var} {i : Nat} {w : Walk} {l : Level} : Applied P f c → Param P g i q →
      Dem G P cfg (.var g q) w l → Dem G P cfg (.var f c) (.capture g i :: w) l
inductive Held (G : Types) (P : Program) (cfg : Cfg) : Lean.Name → Var → Prop
  | made {f : Lean.Name} {K : List (Var × Nat)} {x : Var} {e : Expr} : Lets P f K x e → sourced cfg (binder P f) x e = true →
      counted cfg e = true → Held G P cfg f x
  | derived {f : Lean.Name} {K : List (Var × Nat)} {x y : Var} {e : Expr} : Lets P f K x e → y ∈ reads cfg (binder P f) x e →
      Held G P cfg f y → Held G P cfg f x
  | fixed {f : Lean.Name} {i : Nat} {q : Var} : Param P f i q → cfg.fixed f = true → ¬ Borrowed P f q → Held G P cfg f q
  | param {f : Lean.Name} {i : Nat} {q : Var} : Param P f i q → cfg.fixed f = false → Dem G P cfg (.var f q) [] .owned → Held G P cfg f q
  | lifted {f : Lean.Name} {i : Nat} {q : Var} {w : Walk} : Param P f i q → cfg.fixed f = false →
      (cfg.projOwn = true ∨ cfg.uniq f q = true) → Dem G P cfg (.var f q) w .owned → Held G P cfg f q
  | jp {f : Lean.Name} {q y : Var} : Jumps P f q y → Dem G P cfg (.var f q) [] .owned → Held G P cfg f q
end

def Owns (G : Types) (P : Program) (cfg : Cfg) (f : Lean.Name) (q : Var) : Prop :=
  (cfg.fixed f = true ∧ ¬ Borrowed P f q) ∨
  (cfg.fixed f = false ∧ (Dem G P cfg (.var f q) [] .owned ∨
    ((cfg.projOwn = true ∨ cfg.uniq f q = true) ∧ ∃ w, Dem G P cfg (.var f q) w .owned)))

def ModesSpec (G : Types) (P : Program) (cfg : Cfg) (m : Lean.Name → Var → Place → Level) : Prop :=
  ∀ (f : Lean.Name) (x : Var) (π : Place) (l : Level), l ≠ .borrowed →
    (l ≤ m f x π ↔ ∃ t w, subj P (.var f x) = some t ∧ summary G t w = some π ∧ Dem G P cfg (.var f x) w l)

def Sole (h : Array Cell) (v : Val) : Prop :=
  ∀ a, v = .ref a → ∃ c, h[a]? = some c ∧ c.freed = false ∧ c.persistent = false ∧ c.rc = 1

def ctorOf (h : Array Cell) (lay : Ty) : Val → Option (Nat × Array Val)
  | .ref a =>
    match h[a]? with
    | some c =>
      if c.freed then none else
      match c.obj with
      | .ctor t os _ => some (t, os)
      | _ => none
    | none => none
  | .struct fs => some (structCtor lay, fs)
  | .sum t fs => some (t, fs)
  | .int _ | .f64 _ | .f32 _ | .iw _ | .box _ => none

def elemsOf : Obj → List Val
  | .arr xs => xs.toList
  | .sarr t xs => if t.strided then (strideElems t xs).toList else xs.toList
  | .ctor .. | .nat _ | .bigint _ | .str _ | .clo .. | .mref _ => []

inductive Child (G : Types) (h : Array Cell) : TL → Val → Step → TL → Val → Prop
  | field {tl : TL} {v w : Val} {c i k : Nat} {os : Array Val} {fk : Ty.Lean} {ty : LTy} {lay : Ty} : ctorOf h tl.lay v = some (c, os) →
      G.slotShape tl.ty tl.lay c i = some (.obj k, ty, lay) → (G.fieldKey tl c i).all (· == fk) → os[k]? = some w →
      Child G h tl v (.field c i) { key := fk, ty, lay } w
  | elem {tl : TL} {e : LTy} {a : Nat} {cl : Cell} {w : Val} {ek : Ty.Lean} : tl.ty = .array e → tl.key.elem?.all (· == ek) →
      h[a]? = some cl → cl.freed = false → w ∈ elemsOf cl.obj → Child G h tl (.ref a) .elem { key := ek, ty := e, lay := elemLay tl.lay } w
  | fixed {tl : TL} {e : LTy} {fs : Array Val} {w : Val} {ek : Ty.Lean} : tl.ty = .array e → tl.key.elem?.all (· == ek) → w ∈ fs →
      Child G h tl (.struct fs) .elem { key := ek, ty := e, lay := elemLay tl.lay } w
  | capture {tl tl' : TL} {a ar i : Nat} {cl : Cell} {f : Lean.Name} {args : Array Val} {w : Val} : tl.ty.isFn = true → h[a]? = some cl →
      cl.freed = false → cl.obj = .clo f ar args → args[i]? = some w → G.held f i = some tl' →
      Child G h tl (.ref a) (.capture f i) tl' w

def Shaped (G : Types) (h : Array Cell) (tl : TL) (v : Val) : Prop :=
  match tl.ty with
  | .data .. =>
    (∃ c, (v = .box c ∨ ∃ n : UInt64, v = .int n ∧ n.toNat = c) ∧ (G.ctors tl.ty)[c]? = some []) ∨
    ∃ c os fs, ctorOf h tl.lay v = some (c, os) ∧ (G.ctors tl.ty)[c]? = some fs ∧
      ∀ i, i < fs.length → ∃ sl ty lay, G.slotShape tl.ty tl.lay c i = some (sl, ty, lay) ∧ ∀ k, sl = .obj k → k < os.size
  | .array _ =>
    (∃ a cl, v = .ref a ∧ h[a]? = some cl ∧ cl.freed = false ∧ ((∃ xs, cl.obj = .arr xs) ∨ ∃ t xs, cl.obj = .sarr t xs)) ∨
    ∃ fs, v = .struct fs
  | .never => False
  | .scalar | .leaf | .var .. | .fn .. | .lam .. | .any => True

def Walked : LTy → Prop
  | .data .. | .array _ => True
  | .scalar | .leaf | .var .. | .fn .. | .lam .. | .any | .never => False

inductive ValTy (G : Types) (h : Array Cell) : TL → Val → Prop
  | mk {tl : TL} {v : Val} : Shaped G h tl v →
      (Walked tl.ty → ∀ s tl' w, Child G h tl v s tl' w → ValTy G h tl' w) → ValTy G h tl v

def ExclAt (G : Types) (h : Array Cell) : Walk → TL → Val → Prop
  | [], _, v => Sole h v
  | s :: w, tl, v => Sole h v ∧ ∀ tl' v', Child G h tl v s tl' v' → ExclAt G h w tl' v'

def Excl (G : Types) (h : Array Cell) (tl : TL) (v : Val) (π : Place) : Prop :=
  ∀ w, summary G tl.ty w = some π → ExclAt G h w tl v

inductive Under (h : Array Cell) (v : Val) : Nat → Prop
  | here {a : Nat} : a ∈ v.refs → Under h v a
  | step {b a : Nat} : Under h v b → Refers h b a → Under h v a

def Sep (h : Array Cell) (v : Val) : Prop := ∀ a, Under h v a → Sole h (.ref a)

def kids (h : Array Cell) : Val → List Val
  | .ref a =>
    match h[a]? with
    | some c => if c.freed then [] else c.obj.children
    | none => []
  | .struct fs | .sum _ fs => fs.toList
  | .int _ | .f64 _ | .f32 _ | .iw _ | .box _ => []

inductive Covered (G : Types) (h : Array Cell) : TL → Val → Prop
  | mk {tl : TL} {v : Val} (s : Val → Step) (tl' : Val → TL) : (∀ a, v = .ref a → Live h a) →
      (∀ w, w ∈ kids h v → Child G h tl v (s w) (tl' w) w) → (∀ w, w ∈ kids h v → Covered G h (tl' w) w) → Covered G h tl v

def Sim (G : Types) (R : LTy → LTy → Prop) : Prop := ∀ a b, R a b →
  b = .any ∨ a = .never ∨ (a = .scalar ∧ b ≠ .never) ∨ a = b ∨ (∃ e e', a = .array e ∧ b = .array e' ∧ R e e') ∨
    (∃ ps r, a = .fn ps r ∧ b = .closure) ∨
    (∃ ps r qs s, a = .fn ps r ∧ b = .fn qs s ∧ ps.length = qs.length ∧ R r s ∧
      ∀ (i : Nat) (p q : LTy), ps[i]? = some p → qs[i]? = some q → R q p) ∨
    (∃ n as m bs, a = .data n as ∧ b = .data m bs ∧ (G.ctors a).length = (G.ctors b).length ∧
      ∀ (c : Nat) (ls ms : List LField), (G.ctors a)[c]? = some ls → (G.ctors b)[c]? = some ms → ls.length = ms.length ∧
        ∀ (i : Nat) (f g : LField), ls[i]? = some f → ms[i]? = some g → f.lean = g.lean ∧ R f.ty g.ty)

def sub (G : Types) (a b : LTy) : Prop := ∃ R, Sim G R ∧ R a b

inductive Lays (G : Types) : LTy → Ty → Prop
  | scalar {t : Ty} : Lays G .scalar t
  | leaf : Lays G .leaf .obj
  | int : Lays G .leaf .int
  | bytes {t : Ty} : t.holds = false → Lays G .leaf (.arr t)
  | lean {n : String} {as : List LTy} : Lays G (.data n as) .obj
  | adt {n : String} {m : Ty.Key} {as : List LTy} {t : LTy} : G.of m = some t → sub G t (.data n as) → Lays G (.data n as) (.adt m)
  | sum {n : String} {m : Ty.Key} {as : List LTy} {t : LTy} : G.of m = some t → sub G t (.data n as) → Lays G (.data n as) (.sum m)
  | struct {n : String} {nm : Ty.Key} {as : List LTy} {r : Rec} {ls : List LField} : (G.ctors (.data n as))[r.cidx]? = some ls →
      ls.length = r.fields.length → (∀ (i : Nat) (f : LField) (q : Slot × Ty), ls[i]? = some f → r.fields[i]? = some q → Lays G f.ty q.2) →
      Lays G (.data n as) (.struct nm r)
  | var {i : Nat} {as : List LTy} : Lays G (.var i as) .obj
  | arrLean {e : LTy} : Lays G (.array e) .obj
  | arr {e : LTy} {t : Ty} : Lays G e t → Lays G (.array e) (.arr t)
  | fixed {e : LTy} {nm : Ty.Key} {r : Rec} : (∀ q, q ∈ r.fields → Lays G e q.2) → Lays G (.array e) (.struct nm r)
  | fn {ps : List LTy} {r : LTy} : Lays G (.fn ps r) .obj
  | any {t : Ty} : Lays G .any t
  | never {t : Ty} : Lays G .never t
  | word {t : Ty} : t.holds = false → Lays G .leaf t

structure Types.Wf (G : Types) : Prop where
  adt : ∀ a, a ∈ G.adts → ∀ t, G.of a.name = some t → ∀ k, k ∈ a.ctors → ∃ ls : List LField, (G.ctors t)[k.cidx]? = some ls ∧
    ls.length = k.fields.length ∧
      ∀ (i : Nat) (f : LField) (af : Rec.Field), ls[i]? = some f → k.placed[i]? = some af → af.lean = f.lean ∧ Lays G f.ty af.ty
  sum : ∀ a, a ∈ G.adts → ∀ t, G.of a.name = some t → ∀ (c : Nat) (ts : List Ty), a.vals[c]? = some ts → ∃ ls : List LField, (G.ctors t)[c]? = some ls ∧
    ls.length = ts.length ∧ ∀ (i : Nat) (f : LField) (t : Ty), ls[i]? = some f → ts[i]? = some t → Lays G f.ty t

def flat (t : LTy) : Bool := t == .scalar || t == .leaf

def srcOkWith (G : Types) (cfg : Cfg) (look : Var → Option TL) (K : List (Var × Nat)) (x : Var) (tl : TL) (ct : Bool) (e : Expr) : Bool :=
  let viaEdges := (edgesWith G cfg look K x e).any fun p =>
    match p.2 with
    | .same | .child _ => true
    | .part _ => false
  ct || match e with
  | .var _ | .proj .. | .field .. | .vfield .. => viaEdges
  | .conv c _ =>
    match c.kind tl.key with
    | .box | .unbox | .rebox | .retag | .reshape => viaEdges
    | .natBox | .natSmall => flat tl.ty
  | .call g _ => (G.fns.lookup g).isSome || (G.sig g).isSome
  | .lit (.str _) | .lit (.nat _) | .lit (.static _) | .arith .. | .natCmp .. | .wide .. => flat tl.ty
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit .erased | .lit (.boxed ..) => true
  | .pap .. => tl.ty.isFn
  | .ctor c _ _ _ fs | .reuse _ c _ _ _ _ fs => isData tl.ty && fs.all fun p => (G.fieldAt tl c p.1).isSome
  | .mk _ => isData tl.ty || isArray tl.ty
  | .vmk .. => isData tl.ty
  | .ap f ys => ((look f.var).bind fun tf => tf.ty.applied ys.length).isSome
  | .reset .. => false
  | .prim g _ => (G.sig g).isSome || (!tl.lay.holds && flat tl.ty)
  | .op (.arr op _) ys =>
    match op with
    | .mkEmpty | .replicate => isArray tl.ty
    | .extract => (ys.head?.bind fun y => (lookOp look y).map (·.ty)) == some tl.ty
    | .size | .usize | .small _ => flat tl.ty
    | .get | .uget | .getBor | .ugetBor | .get! | .getBor! | .set! | .set | .uset | .push | .pop | .swap | .swapIfInBounds | .reverse | .shrink | .append => true
  | .op o _ => o.place.isSome || (!tl.lay.holds && flat tl.ty)

def srcOk (G : Types) (P : Program) (cfg : Cfg) (f : Lean.Name) (K : List (Var × Nat)) (x : Var) (tl : TL) (ct : Bool) (e : Expr) : Bool :=
  srcOkWith G cfg (binder P f) K x tl ct e

def opTy (P : Program) (f : Lean.Name) (a : Operand) : Option LTy := a.cast.or (subj P (.var f a.var))

structure TypesOk (G : Types) (cfg : Cfg) (P : Program) : Prop where
  wf : G.Wf
  lays : ∀ d, d ∈ P.decls → ∀ x tl, (x, tl) ∈ Decl.binders d → Lays G tl.ty tl.lay
  ret : ∀ d, d ∈ P.decls → Lays G d.ret.ty d.ret.lay
  source : ∀ f K x ct e tl, Binds P f K x ct e → binder P f x = some tl → tl.ty = .any ∨ srcOk G P cfg f K x tl ct e = true
  same : ∀ f K x ct e a tx ty, Binds P f K x ct e → (a, Edge.same) ∈ typed G P cfg f K x ct e → subj P (.var f x) = some tx →
    opTy P f a = some ty → sub G ty tx
  child : ∀ f K x ct e a s tx ty, Binds P f K x ct e → (a, Edge.child s) ∈ typed G P cfg f K x ct e → subj P (.var f x) = some tx →
    opTy P f a = some ty → tx = .any ∨ ∃ u, G.step ty s = some u ∧ sub G u tx
  part : ∀ f K x ct e a s tx ty, Binds P f K x ct e → (a, Edge.part s) ∈ typed G P cfg f K x ct e → subj P (.var f x) = some tx →
    (∀ g i, s ≠ .capture g i) → opTy P f a = some ty → tx = .any ∨ ∃ u, G.step tx s = some u ∧ sub G ty u
  jump : ∀ f q a tq ty, JumpsOp P f q a → subj P (.var f q) = some tq → opTy P f a = some ty → sub G ty tq
  call : ∀ f g K x ct ys kinds ps r tx, Binds P f K x ct (.call g ys) → sigOf G P g = some (kinds, ps, r) → subj P (.var f x) = some tx →
    ∃ ts : List LTy, (ct = false → sub G (r.inst ts) tx) ∧
      ∀ (i : Nat) (a : Operand) (tq ty : LTy), ys[i]? = some a → ps[i]? = some tq → opTy P f a = some ty → sub G ty (tq.inst ts)
  prim : ∀ f g K x ct ys kinds ps r tx, Binds P f K x ct (.prim g ys) → G.sig g = some (kinds, ps, r) → subj P (.var f x) = some tx →
    ∃ ts : List LTy, (ct = false → sub G (r.inst ts) tx) ∧
      ∀ (i : Nat) (a : Operand) (tq ty : LTy), ys[i]? = some a → ps[i]? = some tq → opTy P f a = some ty → sub G ty (tq.inst ts)
  op : ∀ f o K x ct ys kinds ps r tx, Binds P f K x ct (.op o ys) → o.place = some (kinds, ps, r) → subj P (.var f x) = some tx →
    ∃ ts : List LTy, (ct = false → sub G (r.inst ts) tx) ∧
      ∀ (i : Nat) (a : Operand) (tq ty : LTy), ys[i]? = some a → ps[i]? = some tq → opTy P f a = some ty → sub G ty (tq.inst ts)
  pap : ∀ f g K x ct s n ys kinds ps r tx, Binds P f K x ct (.pap g s n ys) → sigOf G P g = some (kinds, ps, r) → subj P (.var f x) = some tx →
    ∃ ts : List LTy, (ct = false → sub G (LTy.arrow ((ps.drop ys.length).map (·.inst ts)) (r.inst ts)) tx) ∧
      ∀ (i : Nat) (a : Operand) (tq ty : LTy), ys[i]? = some a → ps[i]? = some tq → opTy P f a = some ty → sub G ty (tq.inst ts)
  ap : ∀ f K x ct c ys tc tx, Binds P f K x ct (.ap c ys) → opTy P f c = some tc → subj P (.var f x) = some tx →
    (ct = false → ∀ u, tc.applied ys.length = some u → sub G u tx) ∧
      ∀ (i : Nat) (a : Operand) (tq ty : LTy), ys[i]? = some a → tc.argTys[i]? = some tq → opTy P f a = some ty → sub G ty tq
  rets : ∀ f a tr t, RetsOp P f a → opTy P f a = some tr → subj P (.res f) = some t → sub G tr t

def Ensurable (G : Types) (t : LTy) (π : Place) : Prop :=
  (∀ p ∈ π.steps, ∀ f i, p.1 ≠ .capture f i) ∧
  ∃ u, (π.tys G t).getLast? = some u ∧ (u = .scalar ∨ u = .leaf ∨ (∃ n as, u = .data n as) ∨ ∃ e, u = .array e)

structure Ensured (G : Types) (tl : TL) (A : List Place) (st : St) (v : Val) (st' : St) (v' : Val) : Prop where
  same : ∃ n o s s', observe n v st = .ok (o, s) ∧ observe n v' st' = .ok (o, s')
  excl : ∀ π, π ∈ A → Excl G st'.heap tl v' π
  frame : ∀ u n o s, observe n u st = .ok (o, s) → ∃ s', observe n u st' = .ok (o, s')
  counts : ∀ R, Exact st.heap (v.refs ++ R) → Exact st'.heap (v'.refs ++ R)
  rest : { st' with heap := st.heap } = st

structure Supply where
  excl : List Place := []

def Supply.Holds (G : Types) (h : Array Cell) (tl : TL) (v : Val) (s : Supply) : Prop := ∀ π, π ∈ s.excl → Excl G h tl v π

def Supply.deep (G : Types) (t : LTy) (s : Supply) : Prop := ∀ w π, summary G t w = some π → π ∈ s.excl



end Hpl.Place
