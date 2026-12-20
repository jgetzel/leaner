module

public import Hpl.Front.IR.Expr
import Std.Data.DTreeMap.Internal.Operations
public import Hpl.Front.CatchAll
open Gear

public section

namespace Hpl

@[exhaustive] inductive Code where
  | let (x : Var) (ty : Place.TL) (cast : Bool) (e : Expr) (k : Code)
  | jp (j : JoinId) (params : List (Var × Place.TL)) (ct : JpContract) (body : Code) (k : Code)
  | jmp (j : JoinId) (args : List Operand)
  | cases (x : Operand) (alts : List (Nat × Code)) (dflt : Option Code)
  | ret (x : Operand)
  | unreachable
  | inc (x : Var) (n : Nat) (k : Code)
  | dec (x : Var) (k : Code)
  deriving Inhabited

mutual
def Code.reprAt : Code → Nat → Std.Format
  | .let x t ct e k, p => reprCtor "Hpl.Code.let" [reprArg x, reprArg t, reprArg ct, reprArg e, Code.reprAt k max_prec] p
  | .jp j ps ct b k, p => reprCtor "Hpl.Code.jp" [reprArg j, reprArg ps, reprArg ct, Code.reprAt b max_prec, Code.reprAt k max_prec] p
  | .jmp j xs, p => reprCtor "Hpl.Code.jmp" [reprArg j, reprArg xs] p
  | .cases x alts d, p =>
    reprCtor "Hpl.Code.cases" [reprArg x, reprList (Code.reprAlts alts), Code.reprDflt d] p
  | .ret x, p => reprCtor "Hpl.Code.ret" [reprArg x] p
  | .unreachable, p => reprCtor "Hpl.Code.unreachable" [] p
  | .inc x n k, p => reprCtor "Hpl.Code.inc" [reprArg x, reprArg n, Code.reprAt k max_prec] p
  | .dec x k, p => reprCtor "Hpl.Code.dec" [reprArg x, Code.reprAt k max_prec] p
def Code.reprAlts : List (Nat × Code) → List Std.Format
  | [] => []
  | (n, c) :: as => reprPair (repr n) (Code.reprAt c 0) :: Code.reprAlts as
def Code.reprDflt : Option Code → Std.Format
  | none => "none"
  | some c => Repr.addAppParen ("some " ++ Code.reprAt c max_prec) max_prec
end

instance : Repr Code := ⟨Code.reprAt⟩

@[exhaustive] inductive Code.F (α : Type) where
  | let (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) (k : α)
  | jp (j : JoinId) (ps : List (Var × Place.TL)) (jc : JpContract) (b k : α)
  | jmp (j : JoinId) (xs : List Operand)
  | cases (x : Operand) (alts : List (Nat × α)) (d : Option α)
  | ret (x : Operand)
  | unreachable
  | inc (x : Var) (n : Nat) (k : α)
  | dec (x : Var) (k : α)

@[expose, inline] def Code.F.map {α β : Type} (f : α → β) : Code.F α → Code.F β
  | .let x t ct e k => .let x t ct e (f k)
  | .jp j ps jc b k => .jp j ps jc (f b) (f k)
  | .jmp j xs => .jmp j xs
  | .cases x alts d => .cases x (alts.map fun p => (p.1, f p.2)) (d.map f)
  | .ret x => .ret x
  | .unreachable => .unreachable
  | .inc x n k => .inc x n (f k)
  | .dec x k => .dec x (f k)

@[expose] def Code.F.children {α : Type} : Code.F α → List α
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => [k]
  | .jp _ _ _ b k => [b, k]
  | .cases _ alts d => alts.map (·.2) ++ d.toList
  | .jmp .. | .ret _ | .unreachable => []

@[inline] def Code.F.seq {m : Type → Type} [Monad m] {α : Type} : Code.F (m α) → m (Code.F α)
  | .let x t ct e k => .let x t ct e <$> k
  | .jp j ps jc b k => do let b ← b; return .jp j ps jc b (← k)
  | .jmp j xs => pure (.jmp j xs)
  | .cases x alts d => do let alts ← listA (fun p => (p.1, ·) <$> p.2) alts; return .cases x alts (← optA id d)
  | .ret x => pure (.ret x)
  | .unreachable => pure .unreachable
  | .inc x n k => .inc x n <$> k
  | .dec x k => .dec x <$> k

@[expose] def Code.out : Code → Code.F Code
  | .let x t ct e k => .let x t ct e k
  | .jp j ps jc b k => .jp j ps jc b k
  | .jmp j xs => .jmp j xs
  | .cases x alts d => .cases x alts d
  | .ret x => .ret x
  | .unreachable => .unreachable
  | .inc x n k => .inc x n k
  | .dec x k => .dec x k

def Code.F.embed : Code.F Code → Code
  | .let x t ct e k => .let x t ct e k
  | .jp j ps jc b k => .jp j ps jc b k
  | .jmp j xs => .jmp j xs
  | .cases x alts d => .cases x alts d
  | .ret x => .ret x
  | .unreachable => .unreachable
  | .inc x n k => .inc x n k
  | .dec x k => .dec x k

theorem Code.F.map_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Code.F α) : (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> simp [Code.F.map, Option.map_map, Function.comp_def]

mutual
@[specialize] def Code.walk {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) (r : ρ) : Code → γ
  | c@(.let x t ct e k) => inline (s r c (.let x t ct e (Code.walk s · k)))
  | c@(.jp j ps jc b k) => inline (s r c (.jp j ps jc (Code.walk s · b) (Code.walk s · k)))
  | c@(.jmp j xs) => inline (s r c (.jmp j xs))
  | c@(.cases x alts d) => inline (s r c (.cases x (Code.walkAlts s alts) (Code.walkDflt s d)))
  | c@(.ret x) => inline (s r c (.ret x))
  | .unreachable => inline (s r .unreachable .unreachable)
  | c@(.inc x n k) => inline (s r c (.inc x n (Code.walk s · k)))
  | c@(.dec x k) => inline (s r c (.dec x (Code.walk s · k)))
@[specialize] def Code.walkAlts {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) : List (Nat × Code) → List (Nat × (ρ → γ))
  | [] => []
  | (n, a) :: as => (n, (Code.walk s · a)) :: Code.walkAlts s as
@[specialize] def Code.walkDflt {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) : Option Code → Option (ρ → γ)
  | none => none
  | some a => some (Code.walk s · a)
end

theorem Code.walkAlts_eq {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) :
    ∀ alts : List (Nat × Code), Code.walkAlts s alts = alts.map fun p => (p.1, (Code.walk s · p.2))
  | [] => rfl
  | (n, a) :: as => by rw [Code.walkAlts, Code.walkAlts_eq s as]; rfl

theorem Code.walkDflt_eq {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) (d : Option Code) :
    Code.walkDflt s d = d.map fun a => (Code.walk s · a) := by
  cases d <;> rfl

theorem Code.walk_eq {ρ γ : Type} (s : ρ → Code → Code.F (ρ → γ) → γ) (r : ρ) (c : Code) :
    Code.walk s r c = s r c (c.out.map fun a r => Code.walk s r a) := by
  cases c <;> simp only [Code.walk, Code.out, Code.F.map, Code.walkAlts_eq, Code.walkDflt_eq] <;> rfl

abbrev Code.Step (m : Type → Type) (ρ β : Type) := ρ → Code → Code.F (ρ → m β) → m β

@[inline] def Code.walkM {m : Type → Type} {ρ β : Type} (s : Code.Step m ρ β) (r : ρ) (c : Code) : m β := Code.walk s r c

@[inline] def Code.para {γ : Type} (s : Code → Code.F γ → γ) (c : Code) : γ :=
  Code.walk (ρ := Unit) (fun _ c fc => s c (fc.map (· ()))) () c

theorem Code.para_eq {γ : Type} (s : Code → Code.F γ → γ) (c : Code) : Code.para s c = s c (c.out.map (Code.para s)) := by
  unfold Code.para
  rw [Code.walk_eq, Code.F.map_map]
  rfl

structure Code.Scope (ρ : Type) where
  letK : ρ → Var → Place.TL → Expr → ρ := fun r _ _ _ => r
  jpBody : ρ → JoinId → List (Var × Place.TL) → JpContract → ρ := fun r _ _ _ => r
  jpK : ρ → JoinId → List (Var × Place.TL) → JpContract → ρ := fun r _ _ _ => r
  alt : ρ → Operand → Nat → ρ := fun r _ _ => r
  dflt : ρ → Operand → List Nat → ρ := fun r _ _ => r
  rcK : ρ → Var → ρ := fun r _ => r

@[expose, inline] def Code.F.enter {ρ γ : Type} (sc : Code.Scope ρ) (r : ρ) : Code.F (ρ → γ) → Code.F γ
  | .let x t ct e k => .let x t ct e (k (sc.letK r x t e))
  | .jp j ps jc b k => .jp j ps jc (b (sc.jpBody r j ps jc)) (k (sc.jpK r j ps jc))
  | .jmp j xs => .jmp j xs
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2 (sc.alt r x p.1))) (d.map (· (sc.dflt r x (alts.map (·.1)))))
  | .ret x => .ret x
  | .unreachable => .unreachable
  | .inc x n k => .inc x n (k (sc.rcK r x))
  | .dec x k => .dec x (k (sc.rcK r x))

structure Code.Rewrite (m : Type → Type) [Monad m] (ρ : Type) where
  scope : Code.Scope ρ := {}
  node : ρ → Code → Code.F (m Code) → m Code := fun _ _ f => Code.F.embed <$> f.seq

@[inline] def Code.rewriteM {m : Type → Type} [Monad m] {ρ : Type} (w : Code.Rewrite m ρ) (r : ρ) (c : Code) : m Code :=
  Code.walkM (fun r c f => w.node r c (f.enter w.scope r)) r c

@[inline] def Code.rewrite {ρ : Type} (w : Code.Rewrite Id ρ) (r : ρ) (c : Code) : Code := Code.rewriteM w r c

theorem Code.rewriteM_eq {m : Type → Type} [Monad m] {ρ : Type} (w : Code.Rewrite m ρ) (r : ρ) (c : Code) :
    Code.rewriteM w r c = w.node r c ((c.out.map fun a r => Code.rewriteM w r a).enter w.scope r) := by
  unfold Code.rewriteM Code.walkM
  rw [Code.walk_eq]

structure Code.Visit (m : Type → Type) [Monad m] (ρ : Type) where
  scope : Code.Scope ρ := {}
  pre : ρ → Code → m Bool := fun _ _ => pure true

@[inline] def Code.visitM {m : Type → Type} [Monad m] {ρ : Type} (v : Code.Visit m ρ) (r : ρ) (c : Code) : m Unit :=
  Code.walkM (fun r c f => do if ← v.pre r c then (f.enter v.scope r).children.forM id) r c

structure Code.Hooks (m : Type → Type) [Monad m] (ρ : Type) where
  «let» : ρ → Var → Place.TL → Bool → Expr → Code → m Code → m Code := fun _ x t ct e _ k => (.let x t ct e ·) <$> k
  jp : ρ → JoinId → List (Var × Place.TL) → JpContract → m Code → m Code → m Code := fun _ j ps jc b k => do
    let b ← b
    return .jp j ps jc b (← k)
  jmp : ρ → JoinId → List Operand → m Code := fun _ j xs => pure (.jmp j xs)
  cases : ρ → Operand → List (Nat × m Code) → Option (m Code) → m Code := fun _ x alts d => do
    let alts ← listA (fun p => (p.1, ·) <$> p.2) alts
    return .cases x alts (← optA id d)
  ret : ρ → Operand → m Code := fun _ x => pure (.ret x)
  unreachable : ρ → m Code := fun _ => pure .unreachable
  inc : ρ → Var → Nat → m Code → m Code := fun _ x n k => (.inc x n ·) <$> k
  dec : ρ → Var → m Code → m Code := fun _ x k => (.dec x ·) <$> k

@[inline] def Code.Hooks.toRewrite {m : Type → Type} [Monad m] {ρ : Type} (h : Code.Hooks m ρ) (sc : Code.Scope ρ := {}) : Code.Rewrite m ρ where
  scope := sc
  node r c f := match f with
    | .let x t ct e k => h.let r x t ct e c k
    | .jp j ps jc b k => h.jp r j ps jc b k
    | .jmp j xs => h.jmp r j xs
    | .cases x alts d => h.cases r x alts d
    | .ret x => h.ret r x
    | .unreachable => h.unreachable r
    | .inc x n k => h.inc r x n k
    | .dec x k => h.dec r x k

theorem Code.induct {motive : Code → Prop}
    («let» : ∀ x t ct e k, motive k → motive (.let x t ct e k))
    (jp : ∀ j ps jc b k, motive b → motive k → motive (.jp j ps jc b k))
    (jmp : ∀ j xs, motive (.jmp j xs))
    (cases : ∀ x alts d, (∀ a ∈ alts, motive a.2) → (∀ a ∈ d, motive a) → motive (.cases x alts d))
    (ret : ∀ x, motive (.ret x)) (unreachable : motive .unreachable)
    (inc : ∀ x n k, motive k → motive (.inc x n k)) (dec : ∀ x k, motive k → motive (.dec x k)) (c : Code) : motive c :=
  match c with
  | .let x t ct e k => «let» x t ct e k (Code.induct «let» jp jmp cases ret unreachable inc dec k)
  | .jp j ps jc b k => jp j ps jc b k (Code.induct «let» jp jmp cases ret unreachable inc dec b) (Code.induct «let» jp jmp cases ret unreachable inc dec k)
  | .jmp j xs => jmp j xs
  | .cases x alts d => cases x alts d (fun a _ => Code.induct «let» jp jmp cases ret unreachable inc dec a.2)
      (fun a _ => Code.induct «let» jp jmp cases ret unreachable inc dec a)
  | .ret x => ret x
  | .unreachable => unreachable
  | .inc x n k => inc x n k (Code.induct «let» jp jmp cases ret unreachable inc dec k)
  | .dec x k => dec x k (Code.induct «let» jp jmp cases ret unreachable inc dec k)
termination_by sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem ‹_ ∈ alts›; simp_wf; omega)
    | (have := Option.sizeOf_lt_of_mem ‹_ ∈ d›; simp_wf; omega)

attribute [induction_eliminator] Code.induct

def Code.letExpr? : Code → Option Expr
  | .let _ _ _ e _ => some e
  | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable .. | .inc .. | .dec .. => none

def Expr.closFns : Expr → List Lean.Name
  | .pap g .. => [g]
  | .lit (.static v) => v.clos.map (·.1)
  | .lit (.bool ..) | .lit (.int ..) | .lit (.f64 ..) | .lit (.f32 ..) | .lit (.nat ..) | .lit (.erased ..) | .lit (.str ..) | .lit (.boxed ..) => []
  | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []

section
set_option linter.unusedSimpArgs false

@[expose, inline] def Code.collectStep {α : Type} (f : Code → List α) (t : List α) (c : Code) (fc : Code.F (List α → List α)) : List α := appendL (f c) (match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k t
  | .jp _ _ _ b k => b (k t)
  | .cases _ alts d => alts.foldr (fun a acc => a.2 acc) (match d with | some a => a t | none => t)
  | .jmp .. | .ret _ | .unreachable => t)

@[expose, inline] def Code.collect {α : Type} (f : Code → List α) (c : Code) : List α := Code.walk (ρ := List α) (Code.collectStep f) [] c

theorem Code.foldr_alts {α : Type} (f : Code → List α) (alts : List (Nat × Code))
    (hl : ∀ a ∈ alts, ∀ t, Code.walk (ρ := List α) (Code.collectStep f) t a.2 = Code.walk (ρ := List α) (Code.collectStep f) [] a.2 ++ t) (t : List α) :
    List.foldr (fun a acc => a.snd acc) t (alts.map fun p => (p.fst, fun r => Code.walk (ρ := List α) (Code.collectStep f) r p.snd)) = alts.flatMap (fun x => Code.walk (ρ := List α) (Code.collectStep f) [] x.snd) ++ t := by
  induction alts with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.flatMap_cons]
    rw [ih (fun b hb => hl b (by simp [hb])), hl a (by simp), List.append_assoc]

theorem Code.collect_acc {α : Type} (f : Code → List α) (c : Code) : ∀ t, Code.walk (ρ := List α) (Code.collectStep f) t c = Code.walk (ρ := List α) (Code.collectStep f) [] c ++ t := by
  induction c with
  | «let» x t ct e k ih => intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq, ih t0]
  | jp j ps jc b k ihb ihk =>
    intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]
    simp only [Code.out, Code.F.map, Code.collectStep, appendL_eq]
    rw [ihb (Code.walk (ρ := List α) (Code.collectStep f) t0 k), ihb (Code.walk (ρ := List α) (Code.collectStep f) [] k), ihk t0]
    simp
  | jmp j xs => intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
  | cases x alts d iha ihd =>
    intro t0
    rw [Code.walk_eq, Code.walk_eq (r := [])]
    cases d with
    | none => simp [Code.out, Code.F.map, Code.collectStep, appendL_eq, Code.foldr_alts f alts iha]
    | some a => simp [Code.out, Code.F.map, Code.collectStep, appendL_eq, Code.foldr_alts f alts iha, ihd a rfl t0]
  | ret x => intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
  | unreachable => intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
  | inc x n k ih => intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq, ih t0]
  | dec x k ih => intro t0; rw [Code.walk_eq, Code.walk_eq (r := [])]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq, ih t0]

theorem Code.collect_let : Code.collect f (.let x t ct e k) = f (.let x t ct e k) ++ Code.collect f k := by delta Code.collect; rw [Code.walk_eq]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
theorem Code.collect_jp : Code.collect f (.jp j ps jc b k) = f (.jp j ps jc b k) ++ (Code.collect f b ++ Code.collect f k) := by delta Code.collect; rw [Code.walk_eq]; simp only [Code.out, Code.F.map, Code.collectStep, appendL_eq]; rw [Code.collect_acc f b]
theorem Code.collect_jmp : Code.collect f (.jmp j xs) = f (.jmp j xs) := by delta Code.collect; rw [Code.walk_eq]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
theorem Code.collect_cases : Code.collect f (.cases x alts d) = f (.cases x alts d) ++ (alts.flatMap (Code.collect f ·.2) ++ match d with | some a => Code.collect f a | none => []) := by delta Code.collect; rw [Code.walk_eq]; cases d <;> simp [Code.out, Code.F.map, Code.collectStep, appendL_eq, Code.foldr_alts f alts (fun a _ t => Code.collect_acc f a.2 t)]
theorem Code.collect_ret : Code.collect f (.ret x) = f (.ret x) := by delta Code.collect; rw [Code.walk_eq]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
theorem Code.collect_unreachable : Code.collect f (.unreachable) = f .unreachable := by delta Code.collect; rw [Code.walk_eq]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
theorem Code.collect_inc : Code.collect f (.inc x n k) = f (.inc x n k) ++ Code.collect f k := by delta Code.collect; rw [Code.walk_eq]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]
theorem Code.collect_dec : Code.collect f (.dec x k) = f (.dec x k) ++ Code.collect f k := by delta Code.collect; rw [Code.walk_eq]; simp [Code.out, Code.F.map, Code.collectStep, appendL_eq]

attribute [irreducible, hpl_eqns Code.collect_let Code.collect_jp Code.collect_jmp Code.collect_cases Code.collect_ret Code.collect_unreachable Code.collect_inc Code.collect_dec] Code.collect

@[inline] def Code.any (p : Code → Bool) (c : Code) : Bool := Code.walk (ρ := Unit) (fun _ c fc => p c || match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k ()
  | .jp _ _ _ b k => b () || k ()
  | .cases _ alts d => alts.any (·.2 ()) || (match d with | some a => a () | none => false)
  | .jmp .. | .ret _ | .unreachable => false) () c

attribute [irreducible] Code.any

@[inline] def Code.find? {α : Type} (p : Code → Option α) (c : Code) : Option α := Code.walk (ρ := Unit) (fun _ c fc => match p c with
  | some a => some a
  | none => match fc with
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k ()
    | .jp _ _ _ b k => (b ()).orElse fun _ => k ()
    | .cases _ alts d => (alts.findSome? (·.2 ())).orElse fun _ => d.bind (· ())
    | .jmp .. | .ret _ | .unreachable => none) () c

@[inline] def Code.fold {β : Type} (f : β → Code → β) (b : β) (c : Code) : β := Code.walk (fun b c fc => match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k (f b c)
  | .jp _ _ _ body k => k (body (f b c))
  | .cases _ alts d =>
    let b := alts.foldl (fun b a => a.2 b) (f b c)
    match d with | some a => a b | none => b
  | .jmp .. | .ret _ | .unreachable => f b c) b c

attribute [irreducible] Code.fold

def Code.nodes (c : Code) : List Code := c.collect ([·])

@[inline] def Code.binderOf : Code → List (Var × Place.TL)
  | .let x t _ _ _ => [(x, t)]
  | .jp _ ps _ _ _ => ps
  | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

def Code.binders (c : Code) : List (Var × Place.TL) := c.collect Code.binderOf

attribute [irreducible] Code.binders

@[inline] def Code.binderStep {β : Type} (f : β → Var → Place.TL → β) (b : β) : Code → β
  | .let x t _ _ _ => f b x t
  | .jp _ ps _ _ _ => ps.foldl (fun b q => f b q.1 q.2) b
  | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => b

@[inline] def Code.foldBinders {β : Type} (f : β → Var → Place.TL → β) (b : β) (c : Code) : β := Code.fold (Code.binderStep f) b c

end

@[expose] def Code.calls (c : Code) : List (Lean.Name × List Operand) := c.collect fun
  | .let _ _ _ (.call g xs) _ => [(g, xs)]
  | _ => []

def Code.paps (c : Code) : List (Lean.Name × String × Nat) := c.collect fun
  | .let _ _ _ (.pap g s n _) _ => [(g, s, n)]
  | .let _ _ _ (.lit (.static v)) _ => v.clos
  | _ => catchall% []

def Code.callsTo (f : Lean.Name) (c : Code) : Bool := c.any fun
  | .let _ _ _ (.call g _) _ => g == f
  | _ => false

def Code.jumpsTo (j : JoinId) (c : Code) : Bool := c.any fun
  | .jmp i _ => i == j
  | _ => false

def Code.jumps (c : Code) : List (JoinId × List Operand) := c.collect fun
  | .jmp j xs => [(j, xs)]
  | _ => []

def Code.jumpVars (c : Code) : List (JoinId × List Var) := c.jumps.map fun (j, xs) => (j, xs.map (·.var))

def Code.callVars (c : Code) : List (Lean.Name × List Var) := c.calls.map fun (g, xs) => (g, xs.map (·.var))

def Code.argVarsTo (f : Lean.Name) (c : Code) : List (List Var) := (c.callVars.filter (·.1 == f)).map (·.2)

def Code.callees (c : Code) : List Lean.Name := c.calls.map (·.1)

section
set_option linter.unusedSimpArgs false

@[expose] def Code.nodeCount (c : Code) : Nat := Code.para (fun _ fc => fc.children.sum + 1) c

@[expose] def Code.altsCount (alts : List (Nat × Code)) : Nat := (alts.map (·.2.nodeCount)).sum

@[expose] def Code.dfltCount : Option Code → Nat
  | some a => a.nodeCount
  | none => 0

theorem Code.altsCount_nil : Code.altsCount [] = 0 := rfl

theorem Code.altsCount_cons : Code.altsCount ((n, a) :: as) = a.nodeCount + Code.altsCount as := by
  delta Code.altsCount; simp

theorem Code.nodeCount_let : Code.nodeCount (.let x t ct e k) = k.nodeCount + 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_jp : Code.nodeCount (.jp j ps jc b k) = b.nodeCount + k.nodeCount + 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_jmp : Code.nodeCount (.jmp j xs) = 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_cases : Code.nodeCount (.cases x alts d) = Code.altsCount alts + Code.dfltCount d + 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; cases d <;> simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_ret : Code.nodeCount (.ret x) = 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_unreachable : Code.nodeCount (.unreachable) = 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_inc : Code.nodeCount (.inc x n k) = k.nodeCount + 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]
theorem Code.nodeCount_dec : Code.nodeCount (.dec x k) = k.nodeCount + 1 := by delta Code.nodeCount Code.altsCount Code.dfltCount; rw [Code.para_eq]; simp [Code.out, Code.F.map, Code.F.children, List.map_map, Function.comp_def]

attribute [irreducible, hpl_eqns Code.altsCount_nil Code.altsCount_cons] Code.altsCount
attribute [irreducible, hpl_eqns Code.nodeCount_let Code.nodeCount_jp Code.nodeCount_jmp Code.nodeCount_cases Code.nodeCount_ret Code.nodeCount_unreachable Code.nodeCount_inc Code.nodeCount_dec] Code.nodeCount

end

theorem Code.nodeCount_le_alts {alts : List (Nat × Code)} {ta : Nat × Code} (h : ta ∈ alts) : ta.2.nodeCount ≤ Code.altsCount alts := by
  induction alts with
  | nil => simp at h
  | cons b bs ih =>
    obtain ⟨_, _⟩ := b
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [Code.altsCount]
    · have := ih h; simp [Code.altsCount]; omega

theorem Code.nodeCount_lt_alt {alts : List (Nat × Code)} {ta : Nat × Code} (h : ta ∈ alts) : ta.2.nodeCount < (Code.cases x alts d).nodeCount := by
  have := Code.nodeCount_le_alts h; simp [Code.nodeCount]; omega

theorem Code.nodeCount_lt_dflt {d : Option Code} (h : a ∈ d) : a.nodeCount < (Code.cases x alts d).nodeCount := by
  cases d with
  | none => simp at h
  | some b => simp at h; subst h; simp [Code.nodeCount, Code.dfltCount]; omega

macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply Code.nodeCount_lt_alt) <;> assumption))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply Code.nodeCount_lt_dflt) <;> assumption))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (simp only [Code.nodeCount, Code.dfltCount] <;> grind))

theorem Code.nodeCount_lt_dflt' {d : Option Code} (h : d = some a) : a.nodeCount < (Code.cases x alts d).nodeCount :=
  Code.nodeCount_lt_dflt (a := a) (by simp [h])

theorem Code.altsCount_map {alts : List (Nat × Code)} {f : Nat × Code → Code} (h : ∀ ta ∈ alts, (f ta).nodeCount = ta.2.nodeCount) :
    Code.altsCount (alts.map fun ta => (ta.1, f ta)) = Code.altsCount alts := by
  induction alts with
  | nil => simp [Code.altsCount]
  | cons b bs ih =>
    obtain ⟨t, a⟩ := b
    simp only [List.map_cons, Code.altsCount]
    rw [h (t, a) (by simp), ih (fun ta hta => h ta (by simp [hta]))]

macro_rules | `(tactic| decreasing_trivial) => `(tactic| ((with_reducible apply Code.nodeCount_lt_dflt') <;> assumption))
theorem Code.sizeOf_arm_lt {alts : List (Nat × Code)} {d : Option Code} (h : a ∈ alts.map (·.2) ++ d.toList) : sizeOf a < sizeOf alts + sizeOf d := by
  simp only [List.mem_append, List.mem_map, Option.mem_toList] at h
  rcases h with ⟨ta, hta, rfl⟩ | rfl
  · have := List.sizeOf_lt_of_mem hta
    obtain ⟨t, b⟩ := ta
    simp at this ⊢; omega
  · simp; omega

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Code.sizeOf_arm_lt ‹_ ∈ List.map _ _ ++ _›; (try simp only [Code.cases.sizeOf_spec]); omega))

theorem Code.nodeCount_lt_of_eq {c c0 k : Code} (h : c.nodeCount = c0.nodeCount) (h' : k.nodeCount < c.nodeCount) : k.nodeCount < c0.nodeCount := h ▸ h'

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (subst_vars; with_reducible refine Code.nodeCount_lt_of_eq (by assumption) ?_; decreasing_trivial))

def Code.arm? (alts : List (Nat × Code)) (d : Option Code) (t : Nat) : Option Code := alts.lookup t <|> d

theorem Code.sizeOf_arm? {alts : List (Nat × Code)} {d : Option Code} {t : Nat} {a : Code} (h : Code.arm? alts d t = some a) :
    sizeOf a < sizeOf alts + sizeOf d := by
  unfold Code.arm? at h
  cases hl : alts.lookup t with
  | none => rw [hl] at h; have := Option.sizeOf_lt_of_mem (show a ∈ d by simpa using h); omega
  | some b => rw [hl] at h; cases h; have := List.sizeOf_lookup_lt hl; omega

theorem Code.sizeOf_bind_arm? {o : Option β} {f : β → Nat} {alts : List (Nat × Code)} {d : Option Code} {a : Code}
    (h : (o.bind fun v => Code.arm? alts d (f v)) = some a) : sizeOf a < sizeOf alts + sizeOf d := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  exact Code.sizeOf_arm? h

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Code.sizeOf_arm? ‹Code.arm? _ _ _ = some _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (have := Code.sizeOf_bind_arm? ‹Option.bind _ _ = some _›; simp (config := { failIfUnchanged := false }) at this ⊢ <;> omega))

mutual
def Code.beqWith (eq : Expr → Expr → Bool) (tl : Place.TL → Place.TL → Bool := Place.TL.beq) : Code → Code → Bool
  | .let x t _ e k, .let x' t' _ e' k' => x == x' && (tl t t' && (eq e e' && Code.beqWith eq tl k k'))
  | .jp j ps ct b k, .jp j' ps' ct' b' k' => j == j' && (ps.length == ps'.length && (ps.zip ps').all (fun (p, q) => p.1 == q.1 && tl p.2 q.2) && (ct == ct' && (Code.beqWith eq tl b b' && Code.beqWith eq tl k k')))
  | .jmp j xs, .jmp j' xs' => j == j' && xs == xs'
  | .cases x as d, .cases x' as' d' => x == x' && (Code.beqAlts eq tl as as' && Code.beqDflt eq tl d d')
  | .ret x, .ret x' => x == x'
  | .unreachable, .unreachable => true
  | .inc x n k, .inc x' n' k' => x == x' && (n == n' && Code.beqWith eq tl k k')
  | .dec x k, .dec x' k' => x == x' && Code.beqWith eq tl k k'
  | .let .., _ | .jp .., _ | .jmp .., _ | .cases .., _ | .ret .., _ | .unreachable .., _ | .inc .., _ | .dec .., _ => false
def Code.beqAlts (eq : Expr → Expr → Bool) (tl : Place.TL → Place.TL → Bool) : List (Nat × Code) → List (Nat × Code) → Bool
  | [], [] => true
  | (n, a) :: as, (n', a') :: as' => (n == n' && Code.beqWith eq tl a a') && Code.beqAlts eq tl as as'
  | _, _ => false
def Code.beqDflt (eq : Expr → Expr → Bool) (tl : Place.TL → Place.TL → Bool) : Option Code → Option Code → Bool
  | none, none => true
  | some a, some a' => Code.beqWith eq tl a a'
  | _, _ => false
end

def Expr.eraseTy (e : Expr) : Expr := Expr.plain <| match e with
  | .call f xs => .call f xs
  | .prim f xs => .prim f xs
  | .pap f s n xs => .pap f s n xs
  | e@(.lit _) | e@(.var _) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.op ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => e

inductive Code.Use where
  | arg (x : Var) (e : Expr) (role : Expr.Role) (i : Nat) (tail : Bool)
  | jmp (j : JoinId) (i : Nat)
  | scrut
  | ret
  | rc
  | contract (j : JoinId)

inductive Code.Def where
  | let (e : Expr)
  | param (j : JoinId) (i : Nat)

structure Code.VarF (m : Type → Type) [Pure m] where
  use : Code.Use → Operand → m Operand := fun _ a => pure a
  bind : Code.Def → Var → Place.TL → m (Var × Place.TL) := fun _ x t => pure (x, t)

def Place.Facts.mapVars (g : Var → Var) (f : Place.Facts) : Place.Facts :=
  { f with inPlace := f.inPlace.map fun (s, y) => (s, g y) }

@[inline] def Code.VarF.uses (g : Var → Var) : Code.VarF Id where
  use _ a := a.map g

@[inline] def Code.VarF.alpha (g : Var → Var) : Code.VarF Id where
  use _ a := a.map g
  bind _ x t := (g x, { t with facts := t.facts.mapVars g })

def Code.tailLet : Code → Bool
  | .let x _ _ _ (.ret y) => y.var == x
  | .let .. | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => false

@[inline] def Expr.useOpsM {m : Type → Type} [Monad m] (f : Code.VarF m) (x : Var) (e : Expr) (tail : Bool) : m Expr :=
  e.traverseOps fun role i a => f.use (.arg x e role i tail) a

@[inline] def Code.mapVarsM {m : Type → Type} [Monad m] (f : Code.VarF m) (c : Code) : m Code := Code.rewriteM (ρ := Unit) {
  node := fun _ c fc => match fc with
    | .let x t ct e k => do
      let e' ← e.useOpsM f x c.tailLet
      let (x', t') ← f.bind (.let e) x t
      return .let x' t' ct e' (← k)
    | .jp j ps jc b k => do
      let ps' ← listAi (fun i p => f.bind (.param j i) p.1 p.2) 0 ps
      let jc' ← jc.mapVarsM fun y => (·.var) <$> f.use (.contract j) (.of y)
      let b ← b
      return .jp j ps' jc' b (← k)
    | .jmp j xs => .jmp j <$> listAi (fun i a => f.use (.jmp j i) a) 0 xs
    | .cases x alts d => do
      let x ← f.use .scrut x
      let alts ← listA (fun p => (p.1, ·) <$> p.2) alts
      return .cases x alts (← optA id d)
    | .ret x => .ret <$> f.use .ret x
    | .unreachable => pure .unreachable
    | .inc x n k => do
      let x ← (·.var) <$> f.use .rc (.of x)
      return .inc x n (← k)
    | .dec x k => do
      let x ← (·.var) <$> f.use .rc (.of x)
      return .dec x (← k) } () c

@[inline] def Code.mapVars (f : Code.VarF Id) (c : Code) : Code := Code.mapVarsM f c

structure Code.Map where
  bind : Var → Place.TL → Bool → Expr → Code → Code := .let
  jp : JoinId → List (Var × Place.TL) → JpContract → Code → Code → Code := .jp
  vars : Code.VarF Id := {}

@[inline] def Code.map (f : Code.Map) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e _ k => f.bind x t ct e k
    jp := fun _ j ps jc b k => f.jp j ps (jc.mapVars fun y => (f.vars.use (.contract j) (.of y)).var) b k
    jmp := fun _ j xs => .jmp j (listAi (fun i a => f.vars.use (.jmp j i) a) 0 xs)
    cases := fun _ x alts d => .cases (f.vars.use .scrut x) alts d
    ret := fun _ x => .ret (f.vars.use .ret x)
    inc := fun _ x n k => .inc (f.vars.use .rc (.of x)).var n k
    dec := fun _ x k => .dec (f.vars.use .rc (.of x)).var k }) () c

def Code.mapTL (T : Var → Place.TL → Place.TL) : Code → Code := Code.map {
  bind := fun x t ct e k => .let x (T x t) ct e k
  jp := fun j ps jc b k => .jp j (ps.map fun p => (p.1, T p.1 p.2)) jc b k }

attribute [irreducible] Code.map

def Code.flags (c : Code) : Nat := c.fold (fun n c => match c with
  | .let _ _ _ e _ => n + (e.ops.filter (·.cast.isSome)).length
  | .jmp _ xs => n + (xs.filter (·.cast.isSome)).length
  | .cases x .. | .ret x => if x.cast.isSome then n + 1 else n
  | .jp .. | .unreachable | .inc .. | .dec .. => n) 0

def Code.marks (c : Code) : Nat := c.fold (fun n c => match c with
  | .let _ _ ct _ _ => if ct then n + 1 else n
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => n) 0

def Code.eraseTy : Code → Code := Code.map {
  bind := fun x t _ e k => .let x t.eraseTy false e.eraseTy k
  jp := fun j ps ct b k => .jp j (ps.map fun p => (p.1, p.2.eraseTy)) ct b k
  vars := { use := fun _ a => a.plain } }

def Operand.instTy (σ : List Place.LTy) (a : Operand) : Operand := { a with cast := a.cast.map (·.inst σ) }

def Code.instTy (σ : List Place.LTy) (c : Code) : Code :=
  Code.mapVars { bind := fun _ x t => (x, t.instTy σ), use := fun _ a => a.instTy σ } c

attribute [irreducible] Code.instTy

private theorem length_le_flatMap {f : α → List β} : ∀ {l : List α} {a : α}, a ∈ l → (f a).length ≤ (l.flatMap f).length
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by have := length_le_flatMap (f := f) h; simp only [List.flatMap_cons, List.length_append]; omega

theorem Code.collect_le_let {f : Code → List α} {ct : Bool} : (k.collect f).length ≤ ((Code.let x t ct e k).collect f).length := by
  simp only [Code.collect, List.length_append]; omega

theorem Code.collect_le_inc {f : Code → List α} : (k.collect f).length ≤ ((Code.inc x n k).collect f).length := by
  simp only [Code.collect, List.length_append]; omega

theorem Code.collect_le_dec {f : Code → List α} : (k.collect f).length ≤ ((Code.dec x k).collect f).length := by
  simp only [Code.collect, List.length_append]; omega

theorem Code.collect_le_jp_body {f : Code → List α} : (b.collect f).length ≤ ((Code.jp j ps jc b k).collect f).length := by
  simp only [Code.collect, List.length_append]; omega

theorem Code.collect_le_jp_cont {f : Code → List α} : (k.collect f).length ≤ ((Code.jp j ps jc b k).collect f).length := by
  simp only [Code.collect, List.length_append]; omega

theorem Code.collect_le_alt {f : Code → List α} (h : ta ∈ alts) : (ta.2.collect f).length ≤ ((Code.cases x alts d).collect f).length := by
  have := length_le_flatMap (f := (Code.collect f ·.2)) h
  cases d <;> simp only [Code.collect, List.length_append] <;> omega

theorem Code.collect_le_dflt {f : Code → List α} (h : d = some a) : (a.collect f).length ≤ ((Code.cases x alts d).collect f).length := by
  subst h; simp only [Code.collect, List.length_append]; omega

theorem Code.calls_lt_call {ct : Bool} : k.calls.length < (Code.let x t ct (.call g xs) k).calls.length := by
  simp [Code.calls, Code.collect]

theorem Code.mapVars_let (f : Code.VarF Id) (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) (k : Code) :
    Code.mapVars f (.let x t ct e k) =
      .let (f.bind (.let e) x t).1 (f.bind (.let e) x t).2 ct (e.useOpsM f x (Code.let x t ct e k).tailLet) (Code.mapVars f k) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq _ _ (Code.let x t ct e k)]
  simp only [Code.out, Code.F.map, Code.F.enter]; rfl

theorem Code.mapVars_jp (f : Code.VarF Id) (j : JoinId) (ps : List (Var × Place.TL)) (jc : JpContract) (b k : Code) :
    Code.mapVars f (.jp j ps jc b k) =
      .jp j (ps.zipIdx.map fun q => f.bind (.param j q.2) q.1.1 q.1.2) (jc.mapVars fun y => (f.use (.contract j) (.of y)).var)
        (Code.mapVars f b) (Code.mapVars f k) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq _ _ (Code.jp j ps jc b k)]
  simp only [Code.out, Code.F.map, Code.F.enter, listAi_id, JpContract.mapVarsM_id]; rfl

theorem Code.mapVars_jmp (f : Code.VarF Id) (j : JoinId) (xs : List Operand) :
    Code.mapVars f (.jmp j xs) = .jmp j (xs.zipIdx.map fun q => f.use (.jmp j q.2) q.1) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq _ _ (Code.jmp j xs)]
  show Code.jmp j (listAi (f := Id) (fun i a => f.use (.jmp j i) a) 0 xs) = _
  rw [listAi_id]

theorem Code.mapVars_cases (f : Code.VarF Id) (x : Operand) (alts : List (Nat × Code)) (d : Option Code) :
    Code.mapVars f (.cases x alts d) = .cases (f.use .scrut x) (alts.map fun p => (p.1, Code.mapVars f p.2)) (d.map (Code.mapVars f)) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq _ _ (Code.cases x alts d)]
  simp only [Code.out, Code.F.map, Code.F.enter, List.map_map, Option.map_map]
  cases d <;> simp only [listA_id, optA_id, List.map_map, Function.comp_def] <;> rfl

theorem Code.mapVars_ret (f : Code.VarF Id) (x : Operand) : Code.mapVars f (.ret x) = .ret (f.use .ret x) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq]; rfl

theorem Code.mapVars_unreachable (f : Code.VarF Id) : Code.mapVars f .unreachable = .unreachable := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq]; rfl

theorem Code.mapVars_inc (f : Code.VarF Id) (x : Var) (n : Nat) (k : Code) :
    Code.mapVars f (.inc x n k) = .inc (f.use .rc (.of x)).var n (Code.mapVars f k) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq _ _ (Code.inc x n k)]; rfl

theorem Code.mapVars_dec (f : Code.VarF Id) (x : Var) (k : Code) :
    Code.mapVars f (.dec x k) = .dec (f.use .rc (.of x)).var (Code.mapVars f k) := by
  unfold Code.mapVars Code.mapVarsM; rw [Code.rewriteM_eq _ _ (Code.dec x k)]; rfl

@[grind =] theorem Code.nodeCount_mapVars (f : Code.VarF Id) (c : Code) : (Code.mapVars f c).nodeCount = c.nodeCount := by
  induction c with
  | «let» x t ct e k ih => rw [Code.mapVars_let, Code.nodeCount_let, Code.nodeCount_let, ih]
  | jp j ps jc b k ihb ihk => rw [Code.mapVars_jp, Code.nodeCount_jp, Code.nodeCount_jp, ihb, ihk]
  | jmp j xs => rw [Code.mapVars_jmp, Code.nodeCount_jmp, Code.nodeCount_jmp]
  | cases x alts d iha ihd =>
    rw [Code.mapVars_cases, Code.nodeCount_cases, Code.nodeCount_cases,
      Code.altsCount_map (f := fun p => Code.mapVars f p.2) (fun ta hta => iha ta hta)]
    cases d with
    | none => rfl
    | some a => simp only [Option.map_some, Code.dfltCount, ihd a rfl]
  | ret x => rw [Code.mapVars_ret, Code.nodeCount_ret, Code.nodeCount_ret]
  | unreachable => rw [Code.mapVars_unreachable]
  | inc x n k ih => rw [Code.mapVars_inc, Code.nodeCount_inc, Code.nodeCount_inc, ih]
  | dec x k ih => rw [Code.mapVars_dec, Code.nodeCount_dec, Code.nodeCount_dec, ih]

end Hpl
