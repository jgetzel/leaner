module

public import Hpl.Front.IR.Decl
import Hpl.Front.IRUtil

public section

namespace Hpl

open Std (HashMap)

def Slot.ty : Slot → Ty
  | .obj _ => .obj
  | .usize _ => .usize
  | .scalar _ _ t => t

inductive Placeholder where
  | nat (n : Nat)
  | erased
  | ctor (cidx : Nat)

def Placeholder.of? : Expr → Option Placeholder
  | .lit (.nat n) => some (.nat n)
  | .lit .erased => some .erased
  | .ctor c 0 0 0 [] => some (.ctor c)
  | _ => catchall% none

def Placeholder.lit : Placeholder → Bool
  | .nat _ | .erased => true
  | .ctor _ => false

inductive Unused where
  | lit (l : Lit)
  | mk (fs : List (Ty × Unused))
  | vmk (cidx : Nat) (fs : List (Ty × Unused))

def Ty.unused (adts : HashMap Ty.Key AdtInfo) : Nat → Ty → Option Unused
  | _, .bool => some (.lit (.bool false))
  | _, t@.u8 | _, t@.u16 | _, t@.u32 | _, t@.u64 | _, t@.usize => some (.lit (.int t 0))
  | _, .f64 => some (.lit (.f64 0))
  | _, .f32 => some (.lit (.f32 0))
  | _, .obj | _, .int | _, .adt _ | _, .arr _ => some (.lit .erased)
  | _, .u128 => none
  | fuel + 1, .struct _ r => (r.fields.mapM fun (f : Slot × Ty) => (Ty.unused adts fuel f.2).map (f.2, ·)).map .mk
  | fuel + 1, .sum n => do
    let a ← adts[n]?
    a.ctors.findSome? fun c => do
      let ts ← a.vals[c.cidx]?
      (ts.mapM fun t => (Ty.unused adts fuel t).map (t, ·)).map (.vmk c.cidx)
  | 0, .struct .. | 0, .sum _ => none

def Ty.unusedFuel : Nat := 8

def Code.wrapLets (ls : List (Var × Place.TL × Bool × Expr)) (k : Code) : Code :=
  ls.foldr (fun (x, t, ct, e) k => .let x t ct e k) k

theorem Code.calls_wrapLets {out : List (Var × Place.TL × Bool × Expr)} (h : out.all (fun q => !(q.2.2.2 matches .call ..)) = true) {k : Code} :
    (Code.wrapLets out k).calls = k.calls := by
  induction out with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨y, t, ct, e⟩ := q
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ih h.2
    simp only [Code.wrapLets, List.foldr_cons] at this ⊢
    cases e <;> simp_all [Code.calls, Code.collect]

def Code.wrapPlain (ls : List (Var × Place.TL × Expr)) (k : Code) : Code :=
  ls.foldr (fun (x, t, e) k => .let x t false e k) k

def Code.wrapPlainArr (ls : Array (Var × Place.TL × Expr)) (k : Code) : Code :=
  ls.foldr (fun (x, t, e) k => .let x t false e k) k

inductive Code.CaseOrder where
  | altsFirst
  | defaultFirst

@[inline] def Code.foldScoped {ρ σ : Type} (order : Code.CaseOrder) (scope : Code.Scope ρ)
    (f : ρ → σ → Code → σ) (r : ρ) (s : σ) (c : Code) : σ :=
  Code.walk (ρ := ρ) (γ := σ → σ) (fun r c fc s =>
    let s := f r s c
    match fc with
    | .let x t _ e k => k (scope.letK r x t e) s
    | .jp j ps jc b k => k (scope.jpK r j ps jc) (b (scope.jpBody r j ps jc) s)
    | .cases x alts d =>
      let branches (s : σ) := alts.foldl (fun s a => a.2 (scope.alt r x a.1) s) s
      let dflt (s : σ) := match d with
        | some b => b (scope.dflt r x (alts.map (·.1))) s
        | none => s
      match order with
      | .altsFirst => dflt (branches s)
      | .defaultFirst => branches (dflt s)
    | .inc x _ k | .dec x k => k (scope.rcK r x) s
    | .jmp .. | .ret _ | .unreachable => s) r c s

@[inline] def Code.useStep {σ : Type} (f : σ → Var → σ) (s : σ) : Code → σ
  | .let _ _ _ e _ => e.vars.foldl f s
  | .jmp _ xs => xs.foldl (fun s a => f s a.var) s
  | .cases x .. | .ret x => f s x.var
  | .inc x .. | .dec x .. => f s x
  | .jp .. | .unreachable => s

@[inline] def Code.countStep (m : HashMap Var Nat) (c : Code) : HashMap Var Nat :=
  c.useStep (fun m x => m.insert x (m.getD x 0 + 1)) m

@[inline] def Code.defStep (m : HashMap Var Expr) : Code → HashMap Var Expr
  | .let x _ _ e _ => m.insert x e
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => m

def Code.defs (c : Code) (m : HashMap Var Expr := {}) : HashMap Var Expr :=
  c.fold Code.defStep m

def Code.defUses (order : Code.CaseOrder) (c : Code) : HashMap Var Expr × HashMap Var Nat :=
  c.foldScoped order {} (fun _ (defs, counts) n => (n.defStep defs, n.countStep counts)) () ({}, {})

def Decl.binderUses (d : Decl) : HashMap Var Place.TL × HashMap Var Nat :=
  let tys := d.params.foldl (fun m p => m.insert p.1 p.2) ({} : HashMap Var Place.TL)
  d.body.fold (fun (tys, counts) n => (n.binderStep (·.insert · ·) tys, n.countStep counts)) (tys, {})

def Decl.deferredBy (d : Decl) (owner : String) : Bool :=
  d.name.toString == owner || d.made.any fun (b, t) => t.isHpl && b.toString == owner

def Code.transferParent? (k : Code) (count : Nat) : Option Var :=
  if count ≤ 1 then source k else none
where
  source : Code → Option Var
    | .let _ _ _ (.proj ..) k | .let _ _ _ (.field ..) k => source k
    | .dec y _ => some y
    | _ => catchall% none

def Code.letList (c : Code) : List (Var × Place.TL × Bool × Expr) := c.collect fun
  | .let x t ct e _ => [(x, t, ct, e)]
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

def Code.tlMap (c : Code) (m : HashMap Var Place.TL := {}) : HashMap Var Place.TL :=
  c.foldBinders (fun m x t => m.insert x t) m

def Code.tyMap (c : Code) (m : HashMap Var Ty := {}) : HashMap Var Ty :=
  c.foldBinders (fun m x t => m.insert x t.lay) m

def Decl.tlMap (d : Decl) : HashMap Var Place.TL := d.foldBinders (fun m x t => m.insert x t) {}

def Decl.tyMap (d : Decl) : HashMap Var Ty := d.foldBinders (fun m x t => m.insert x t.lay) {}

def Code.closFns (c : Code) : List Lean.Name := c.collect fun c => (c.letExpr?.map Expr.closFns).getD []

def Program.closureTargets (p : Program) : Lean.NameSet :=
  p.decls.foldl (fun ns d =>
    let ns := d.body.closFns.foldl (·.insert ·) ns
    d.bakedClosures.foldl (fun ns (f, _, _) => ns.insert f) ns) {}

def Expr.indexedStore? : Expr → Option (Var × Var)
  | .prim f xs => do
    let row ← Prim.row? f
    let .arr .arr aop := row.op | none
    guard aop.writes
    let roles := row.layout f
    guard (roles.contains .idx)
    return ((← xs[← roles.idxOf? .arr]?).var, (← xs[← roles.idxOf? .val]?).var)
  | _ => catchall% none

def Decl.updatesErased (d : Decl) (target : Var → Bool := fun _ => true) : Bool :=
  d.params.any fun (x, t) => target x && t.key.elem? == some .anyTy && d.body.any fun
    | .let _ u _ e _ => u.key.elem? == some .anyTy && e.indexedStore?.any (·.1 == x)
    | _ => catchall% false

end Hpl
