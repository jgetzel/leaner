module

public import Hpl.Front.IR.Ext
import Hpl.Front.CatchAll
public meta import Hpl.Front.CtorEqns
public import Hpl.Front.IR.ConvShape
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.HashMap.Lemmas

public section

namespace Hpl

inductive ArithOp where
  | add | mul | sub | lt | le | eq
  | div | mod | shr
  | subx
  deriving DecidableEq, Repr, Inhabited
inductive WideOp where
  | add | mul | sub
  | div | mod
  | shr | shl
  | lt | le | eq
  | ofWord
  | toWord (ty : Ty)
  | const (n : Nat)
  deriving Repr, Inhabited, BEq

structure Operand where
  var : Var
  cast : Option Place.LTy := none
  deriving Inhabited, DecidableEq

instance : Hashable Operand := ⟨fun a => mixHash (hash a.var) (hash a.cast)⟩
instance : Repr Operand := ⟨fun a p => match a.cast with
  | some t => Repr.addAppParen ("Hpl.Operand.mk " ++ reprArg a.var ++ " " ++ reprArg (some t)) p
  | none => reprPrec a.var p⟩
instance : CoeOut Operand Var := ⟨Operand.var⟩
instance {n : Nat} : OfNat Operand n := ⟨{ var := n }⟩
instance : ToString Operand := ⟨fun a => toString a.var⟩

def Operand.of (x : Var) : Operand := { var := x }
def Operand.map (f : Var → Var) (a : Operand) : Operand := { a with var := f a.var }
def Operand.subst (f : Var → Operand) (a : Operand) : Operand := { var := (f a.var).var, cast := a.cast.or (f a.var).cast }
def Operand.plain (a : Operand) : Operand := { a with cast := none }

@[exhaustive] inductive LateOp where
  | hole | note | fill
  deriving Repr, Inhabited, BEq, DecidableEq

@[exhaustive] inductive FuseOp where
  | faFill | strOfArr | stackLow
  deriving Repr, Inhabited, BEq, DecidableEq

@[exhaustive] inductive LbOp where
  | new | snoc | done | hole | link | fin
  deriving Repr, Inhabited, BEq, DecidableEq

structure DropWin where
  objs : Nat
  bytes : Nat
  slots : List Nat
  moved : Nat
  spine : Bool
  pool : Bool
  deriving Repr, Inhabited, BEq, DecidableEq

@[exhaustive] inductive DropOp where
  | excl | get | owned | free (pool : Bool) | moveout (w : DropWin)
  deriving Repr, Inhabited, BEq, DecidableEq

structure CatOp where
  own : Bool
  leaves : List CatLeaf
  rotl : Option Nat
  deriving Repr, Inhabited, BEq, DecidableEq

@[exhaustive] inductive ExclW where
  | arr (c : Cont) (o : AOp)
  | uswap
  deriving Repr, Inhabited, BEq

@[exhaustive] inductive ExclOp where
  | test
  | ensure (array : Bool)
  | uswap
  | write (w : ExclW)
  | take (o : AOp) (checked : Bool)
  | spare (sarr : Bool)
  deriving Repr, Inhabited, BEq

def ExclW.name : ExclW → Lean.Name
  | .arr c o => (Prim.nameOf? (.arr c o)).getD .anonymous
  | .uswap => `_hpl_uswap

def ExclW.params : ExclW → List ExtParam
  | .arr c o => ((Prim.rows.find? (·.op == .arr c o)).map (·.roles)).getD [] |>.map fun
    | .ty | .prf => { ty := .obj, borrow := false, erased := true }
    | .idx | .idx2 => if o == .uset then { ty := .usize, borrow := false, erased := false } else { ty := .obj, borrow := true, erased := false }
    | .val => { ty := match c with | .arr => .obj | .floats => .f64 | .bytes => .u8, borrow := false, erased := false }
    | _ => { ty := .obj, borrow := false, erased := false }
  | .uswap => [{ ty := .obj, borrow := false, erased := false }, { ty := .usize, borrow := true, erased := false }, { ty := .usize, borrow := true, erased := false }]

def exclName (n : Lean.Name) : Lean.Name := .str (.str .anonymous "_hpl_excl") n.toString

def ExclOp.name : ExclOp → Lean.Name
  | .test => `_hpl_is_exclusive
  | .ensure a => if a then `_hpl_entry_copy else `_hpl_copy_owned
  | .uswap => ExclW.uswap.name
  | .write w => exclName w.name
  | .take o checked => let n := (ExclW.arr .arr o).name; .append `_hpl_take (if checked then n else exclName n)
  | .spare sarr => if sarr then `_hpl_spare_sarr else `_hpl_spare_arr

def ExclW.arrIdx : ExclW → Nat
  | .arr c o => (((Prim.rows.find? (·.op == .arr c o)).map (·.roles)).getD []).idxOf .arr
  | .uswap => 0

def ExclOp.params : ExclOp → List ExtParam
  | .test => [{ ty := .obj, borrow := true, erased := false }]
  | .ensure _ => [{ ty := .obj, borrow := false, erased := false }]
  | .uswap => ExclW.uswap.params
  | .write w => w.params
  | .take op _ => { ty := .obj, borrow := true, erased := true } :: (ExclW.arr .arr op).params
  | .spare _ => [{ ty := .obj, borrow := true, erased := false }, { ty := .usize, borrow := true, erased := false }]

def ExclOp.ret : ExclOp → Ty
  | .test | .spare _ => .bool
  | .ensure _ | .uswap | .write _ | .take .. => .obj

structure FlatSig where
  idx : Nat
  params : List Ty
  ret : Ty
  deriving Repr, Inhabited, BEq

@[exhaustive] inductive CloTarget where
  | decl (g : Lean.Name) (sym : String) (arity : Nat)
  | entry (e base : Lean.Name) (sym : String) (arity : Nat)
  | flat (f base : Lean.Name) (entry : Bool)
  | sig (s : FlatSig)
  deriving Repr, Inhabited, BEq

@[exhaustive] inductive CloOp where
  | get (i : Nat)
  | keep
  | test (t : CloTarget) (k : Nat)
  | call (s : FlatSig)
  deriving Repr, Inhabited, BEq

@[exhaustive] inductive HplOp where
  | arr (op : AOp) (elem : Ty)
  | late (o : LateOp)
  | fuse (o : FuseOp)
  | lb (o : LbOp)
  | drop (o : DropOp)
  | cat (o : CatOp)
  | excl (o : ExclOp)
  | clo (o : CloOp)
  deriving Repr, Inhabited, BEq

def flatPlace (n : Nat) : List Nat × List Place.LTy × Place.LTy :=
  let vs := (List.range n).map fun i => Place.LTy.var i []
  (List.replicate (n + 1) 0, .fn vs (.var n []) :: vs, .var n [])

def HplOp.place : HplOp → Option (List Nat × List Place.LTy × Place.LTy)
  | .late .note => some ([0], [.var 0 [], .scalar], .var 0 [])
  | .clo (.call s) => some (flatPlace s.params.length)
  | .late .hole | .late .fill | .arr .. | .fuse _ | .lb _ | .drop _ | .cat _ | .excl _ | .clo (.get _) | .clo .keep | .clo (.test ..) => none

@[exhaustive] inductive Conv.Mode where
  | copy
  | reuse (old : Operand)
  deriving Repr, Inhabited, BEq

structure Conv where
  src : Ty
  dst : Ty
  mode : Conv.Mode := .copy
  edge : Option Conversion.Edge := none
  sites : Option (List Boundary.Site) := none
  slot : Bool := false
  deriving Repr, Inhabited, BEq

@[exhaustive] inductive Conv.Kind where
  | box
  | unbox
  | rebox
  | natBox
  | natSmall
  | retag
  | reshape
  deriving Repr, Inhabited, BEq, DecidableEq

def Ty.Lean.isNat : Ty.Lean → Bool
  | .bounded _ t => Ty.Lean.isNat t
  | t => catchall% t == .natTy

def Conv.kind (c : Conv) (objKey : Ty.Lean) : Conv.Kind :=
  match c.mode, c.src == .obj, c.dst == .obj with
  | .reuse _, _, _ => .rebox
  | .copy, true, true => .retag
  | .copy, true, false =>
    if c.slot && c.dst.keptInSlot then .retag else if objKey.isNat && c.dst.isScalar then .natSmall else .unbox
  | .copy, false, true =>
    if c.slot && c.src.keptInSlot then .retag else if objKey.isNat && c.src == .usize then .natBox else .box
  | .copy, false, false => if c.src.sameArrayStorage c.dst then .retag else .reshape

@[specialize] def Conv.Mode.traverse {f : Type → Type} [Applicative f] (h : Operand → f Operand) : Conv.Mode → f Conv.Mode
  | .copy => pure .copy
  | .reuse z => .reuse <$> h z

def Conv.Mode.ops : Conv.Mode → List Operand
  | .copy => []
  | .reuse z => [z]

def Conv.Mode.map (r : Operand → Operand) : Conv.Mode → Conv.Mode
  | .copy => .copy
  | .reuse z => .reuse (r z)

def Conv.held (c : Conv) : Ty := if c.src == .obj then c.dst else c.src

def Conv.planned (c : Conv) : Bool := c.edge.isSome

def Conv.Kind.op : Conv.Kind → Conversion.Op
  | .box => .box
  | .unbox => .unbox
  | .rebox => .boxReuse
  | .natBox => .natBox
  | .natSmall => .natSmall
  | .retag => .retag
  | .reshape => .rebuild

def Conv.op (c : Conv) (objKey : Ty.Lean) : Conversion.Op :=
  match c.kind objKey with
  | .reshape => match Conv.shape c.src c.dst with
    | .ok s => s.op
    | .error _ => .rebuild
  | k => k.op

def Conv.lossless (c : Conv) : Bool := Conversion.lossless c.src c.dst

def Conv.Kind.inverse : Conv.Kind → Option Conv.Kind
  | .box => some .unbox
  | .unbox => some .box
  | .natBox => some .natSmall
  | .natSmall => some .natBox
  | .retag => some .retag
  | .reshape => some .reshape
  | .rebox => none

def Conv.layKind (c : Conv) : Conv.Kind := c.kind .anyTy

def Conv.inverts (outer : Conv) (outerKind : Conv.Kind) (inner : Conv) (innerKind : Conv.Kind)
    (sameBox : Ty → Bool := Ty.sameBox {} {} []) : Bool :=
  innerKind.inverse == some outerKind && inner.lossless && inner.mode == .copy && outer.mode == .copy &&
    Ty.sameRep outer.src inner.dst && Ty.sameRep outer.dst inner.src &&
    (outer.slot == inner.slot || sameBox outer.held)

def Conv.withPlan (c : Conv) (p : Conversion) : Conv :=
  { c with src := p.src.lay, dst := p.dst.lay, edge := some p.edge, sites := p.site.map ([·]) }

def Conv.ofPlan (p : Conversion) : Conv :=
  { src := p.src.lay, dst := p.dst.lay, edge := some p.edge, sites := p.site.map ([·]) }

def Conv.plan (c : Conv) (src dst : Ty.Lean) : Option Conversion :=
  c.edge.map fun edge => { src := ⟨src, c.src⟩, dst := ⟨dst, c.dst⟩, edge, op := c.op dst, site := c.sites.bind (·.head?) }

def Conv.reuse? (c : Conv) : Option Operand :=
  match c.mode with
  | .reuse o => some o
  | .copy => none

@[exhaustive] inductive Expr where
  | lit (l : Lit)
  | var (x : Operand)
  | call (f : Lean.Name) (args : List Operand)
  | prim (f : Lean.Name) (args : List Operand)
  | ctor (cidx size usize ssize : Nat) (fields : List (Slot × Operand))
  | proj (s : Slot) (x : Operand)
  | conv (c : Conv) (x : Operand)
  | pap (fn : Lean.Name) (sym : String) (arity : Nat) (args : List Operand)
  | ap (f : Operand) (args : List Operand)
  | arith (op : ArithOp) (x y : Operand)
  | natCmp (op : ArithOp) (x y : Operand) (smallRight : Bool)
  | mk (fields : List Operand)
  | field (i : Nat) (x : Operand)
  | vmk (c : Nat) (fields : List Operand)
  | vfield (c i : Nat) (x : Operand)
  | op (o : HplOp) (args : List Operand)
  | reset (n : Nat) (x : Operand) (moved : List (Nat × Operand))
  | reuse (tok : Operand) (cidx size usize ssize : Nat) (setTag : Bool) (fields : List (Slot × Operand))
  | wide (op : WideOp) (args : List Operand)
  deriving Repr, Inhabited

def Expr.box (ty : Ty) (x : Operand) : Expr := .conv { src := ty, dst := .obj } x

def Expr.unbox (ty : Ty) (x : Operand) : Expr := .conv { src := .obj, dst := ty } x

def Expr.boxReuse (ty : Ty) (x : Operand) (old : Operand) : Expr := .conv { src := ty, dst := .obj, mode := .reuse old } x

def Expr.natSmall (ty : Ty) (x : Operand) : Expr := .conv { src := .obj, dst := ty } x

def Expr.natBox (x : Operand) : Expr := .conv { src := .usize, dst := .obj } x

def Expr.withPlan (e : Expr) (p : Option Conversion) : Expr :=
  match e, p with
  | .conv c x, some q =>
    if q.op == c.op q.dst.key && q.src.lay == c.src && q.dst.lay == c.dst then .conv (c.withPlan q) x else e
  | _, _ => catchall% e

def Expr.conv? : Expr → Option (Conv × Operand)
  | .conv c x => some (c, x)
  | .lit _ | .var _ | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none


def Expr.alias? : Expr → Option Var
  | .var y => some y.var
  | .lit _ | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

inductive Expr.Role where
  | val
  | fn
  | token
  | resetObj
  | moved (i : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

@[inline] def appendL {α : Type} : List α → List α → List α
  | [], b => b
  | [a], b => a :: b
  | a, b => a ++ b

theorem appendL_eq {α : Type} (a b : List α) : appendL a b = a ++ b := by
  unfold appendL; split <;> simp_all

@[specialize] def listAi {f : Type → Type} [Applicative f] {α β : Type} (g : Nat → α → f β) (n : Nat) : List α → f (List β)
  | [] => pure []
  | a :: as => List.cons <$> g n a <*> listAi g (n + 1) as

@[inline] def listA {f : Type → Type} [Applicative f] {α β : Type} (g : α → f β) (xs : List α) : f (List β) := listAi (fun _ => g) 0 xs

@[inline] def optA {f : Type → Type} [Applicative f] {α β : Type} (g : α → f β) : Option α → f (Option β)
  | none => pure none
  | some a => some <$> g a

theorem optA_id {α β : Type} (g : α → Id β) (o : Option α) : optA (f := Id) g o = o.map g := by
  cases o <;> rfl

@[specialize] def Expr.traverseOps {f : Type → Type} [Applicative f] (g : Expr.Role → Nat → Operand → f Operand) : Expr → f Expr
  | .lit l => pure (.lit l)
  | .var y => .var <$> g .val 0 y
  | .call fn ys => .call fn <$> listAi (g .val) 0 ys
  | .prim fn ys => .prim fn <$> listAi (g .val) 0 ys
  | .ctor a b cc d fs => .ctor a b cc d <$> listAi (fun i p => (p.1, ·) <$> g .val i p.2) 0 fs
  | .proj s y => .proj s <$> g .val 0 y
  | .conv c y => (fun y' m => .conv { c with mode := m } y') <$> g .val 0 y <*> c.mode.traverse (g .token 1)
  | .pap fn s n ys => .pap fn s n <$> listAi (g .val) 0 ys
  | .ap fn ys => .ap <$> g .fn 0 fn <*> listAi (g .val) 1 ys
  | .arith o y z => .arith o <$> g .val 0 y <*> g .val 1 z
  | .natCmp o y z s => (.natCmp o · · s) <$> g .val 0 y <*> g .val 1 z
  | .mk ys => .mk <$> listAi (g .val) 0 ys
  | .field i y => .field i <$> g .val 0 y
  | .vmk c ys => .vmk c <$> listAi (g .val) 0 ys
  | .vfield c i y => .vfield c i <$> g .val 0 y
  | .op o ys => .op o <$> listAi (g .val) 0 ys
  | .reset n y mv => .reset n <$> g .resetObj 0 y <*> listAi (fun i p => (p.1, ·) <$> g (.moved p.1) i p.2) 1 mv
  | .reuse w a b cc d st fs => (.reuse · a b cc d st ·) <$> g .token 0 w <*> listAi (fun i p => (p.1, ·) <$> g .val i p.2) 1 fs
  | .wide o ys => .wide o <$> listAi (g .val) 0 ys

abbrev Expr.Ops (α : Type) (_ : Type) : Type := List α

instance : Applicative (Expr.Ops α) where
  pure _ := ([] : List α)
  map _ a := a
  seq a b := appendL a (b ())

theorem listAi_id {β γ : Type} (h : Nat → β → Id γ) : ∀ (xs : List β) (n : Nat), listAi (f := Id) h n xs = (xs.zipIdx n).map fun p => h p.2 p.1
  | [], _ => rfl
  | x :: xs, n => by
    show h n x :: listAi (f := Id) h (n + 1) xs = _
    rw [listAi_id h xs]; rfl

theorem zipIdx_map_fst {α β : Type} (g : α → β) : ∀ (xs : List α) (n : Nat), (xs.zipIdx n).map (fun q => g q.1) = xs.map g
  | [], _ => rfl
  | x :: xs, n => by simp only [List.zipIdx_cons, List.map_cons, zipIdx_map_fst g xs (n + 1)]

theorem listAi_id' {β γ : Type} (h : β → Id γ) (xs : List β) (n : Nat) : listAi (f := Id) (fun _ a => h a) n xs = xs.map h := by
  rw [listAi_id, zipIdx_map_fst]

theorem listA_id {β γ : Type} (h : β → Id γ) (xs : List β) : listA (f := Id) h xs = xs.map h := listAi_id' h xs 0

@[expose] def Expr.ops (e : Expr) : List Operand := e.traverseOps (f := Expr.Ops Operand) fun _ _ a => [a]

@[expose] def Expr.vars (e : Expr) : List Var := e.traverseOps (f := Expr.Ops Var) fun _ _ a => [a.var]

@[expose] def Expr.mapOps (r : Operand → Operand) (e : Expr) : Expr := Id.run (e.traverseOps fun _ _ a => pure (r a))

attribute [irreducible] Expr.ops Expr.vars Expr.mapOps

def Expr.mapOpsIdx (r : Nat → Operand → Operand) (e : Expr) : Expr := Id.run (e.traverseOps fun _ i a => pure (r i a))

def Expr.plain (e : Expr) : Expr := e.mapOps Operand.plain

inductive JpSrc where
  | own
  | lent (ls : List Var)
  | call
  | imm
  deriving Repr, Inhabited, BEq, DecidableEq

structure JpContract where
  params : List (Nat × JpSrc) := []
  smalls : List Var := []
  free : List (Var × List (List Nat × Nat)) := []
  deriving Repr, Inhabited, BEq, DecidableEq

def JpContract.counts (ct : JpContract) : List Nat := ct.params.map (·.1)

def JpContract.ofCounts (cs : List Nat) : JpContract := { params := cs.map fun c => (c, if c == 0 then .call else .own) }

def JpContract.reparam (ct : JpContract) (ps ps' : List (Var × Place.TL)) (parent : Var → Option Var := fun _ => none) : JpContract :=
  if ct.params.isEmpty then ct else
  let cnt (x : Var) : Option Nat := (ps.findIdx? (·.1 == x)).map fun i => ct.counts.getD i 0
  .ofCounts (ps'.map fun (x, t) => if !t.lay.holds then 0 else ((cnt x).or ((parent x).bind cnt)).getD 0)

def JpSrc.mapVarsM {m : Type → Type} [Monad m] (g : Var → m Var) : JpSrc → m JpSrc
  | .own => pure .own
  | .lent ls => .lent <$> listA g ls
  | .call => pure .call
  | .imm => pure .imm

def JpContract.mapVarsM {m : Type → Type} [Monad m] (g : Var → m Var) (ct : JpContract) : m JpContract := do
  let params ← listA (fun (c, s) => (c, ·) <$> s.mapVarsM g) ct.params
  let smalls ← listA g ct.smalls
  let free ← listA (fun (x, sl) => (·, sl) <$> g x) ct.free
  return { params, smalls, free }

def JpSrc.mapVars (g : Var → Var) (s : JpSrc) : JpSrc := Id.run (s.mapVarsM g)

def JpContract.mapVars (g : Var → Var) (ct : JpContract) : JpContract := Id.run (ct.mapVarsM g)

attribute [irreducible] JpSrc.mapVars
theorem JpContract.mapVarsM_id (g : Var → Id Var) (ct : JpContract) : ct.mapVarsM g = ct.mapVars g := by
  delta JpContract.mapVars; rfl

attribute [irreducible] JpContract.mapVars

theorem Expr.Ops.pure_eq {β : Type} (b : β) : (pure b : Expr.Ops α β) = ([] : List α) := rfl
theorem Expr.Ops.map_eq {β γ : Type} (h : β → γ) (a : Expr.Ops α β) : (h <$> a : Expr.Ops α γ) = a := rfl
theorem Expr.Ops.seq_eq {β γ : Type} (a : Expr.Ops α (β → γ)) (b : Expr.Ops α β) :
    (a <*> b : Expr.Ops α γ) = List.append a b := appendL_eq a b
theorem Expr.Ops.listAi_eq {β γ : Type} (h : β → List α) : ∀ (xs : List β) (n : Nat), (listAi (f := Expr.Ops α) (β := γ) (fun _ a => h a) n xs : List α) = xs.flatMap h
  | [], _ => rfl
  | x :: xs, n => by
    show appendL (h x) (listAi (f := Expr.Ops α) (β := γ) (fun _ a => h a) (n + 1) xs) = _
    rw [appendL_eq, Expr.Ops.listAi_eq h xs, List.flatMap_cons]

theorem Expr.flatMap_single {β γ : Type} (h : β → γ) : ∀ xs : List β, xs.flatMap (fun a => [h a]) = xs.map h
  | [] => rfl
  | x :: xs => by simp only [List.flatMap_cons, List.map_cons, Expr.flatMap_single h xs]; rfl

theorem Conv.Mode.traverse_ops {α : Type} (h : Operand → List α) (m : Conv.Mode) : (m.traverse (f := Expr.Ops α) h : List α) = m.ops.flatMap h := by
  cases m <;> simp [Conv.Mode.traverse, Conv.Mode.ops] <;> rfl

theorem Conv.Mode.traverse_id (r : Operand → Operand) (m : Conv.Mode) : @Conv.Mode.traverse (fun t => t) (@Monad.toApplicative (fun t => t) Id.instMonad) r m = m.map r := by
  cases m <;> rfl

theorem IdEq.pure {α : Type} (a : α) : (Pure.pure a : Id α) = a := rfl
theorem IdEq.map {α β : Type} (f : α → β) (x : Id α) : (f <$> x : Id β) = f x := rfl
theorem IdEq.seq {α β : Type} (f : Id (α → β)) (x : Id α) : (f <*> x : Id β) = f x := rfl
theorem IdEq.run {α : Type} (x : Id α) : x.run = x := rfl

hpl_ctor_eqns Expr.ops using Expr.traverseOps, Expr.Ops.pure_eq, Expr.Ops.map_eq, Expr.Ops.seq_eq, Expr.Ops.listAi_eq, Expr.flatMap_single,
  Conv.Mode.traverse_ops, List.append_eq, List.singleton_append, List.map_id'
hpl_ctor_eqns Expr.vars using Expr.traverseOps, Expr.Ops.pure_eq, Expr.Ops.map_eq, Expr.Ops.seq_eq, Expr.Ops.listAi_eq, Expr.flatMap_single,
  Conv.Mode.traverse_ops,
  List.append_eq, List.singleton_append, List.map_id'
hpl_ctor_eqns Expr.mapOps using Expr.traverseOps, listAi_id', Conv.Mode.traverse_id, IdEq.pure, IdEq.map, IdEq.seq, IdEq.run, Id

end Hpl
