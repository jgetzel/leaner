module

public import Lean.Compiler.LCNF.Basic
public import Hpl.Front.LeanWf

public section

namespace Hpl.Lcnf

open Lean Lean.Compiler.LCNF

inductive F (α : Type) where
  | «let» (d : LetDecl .pure) (k : α)
  | «fun» (d : FunDecl .pure) (b k : α)
  | jp (d : FunDecl .pure) (b k : α)
  | jmp (x : FVarId) (args : Array (Arg .pure))
  | cases (c : Cases .pure) (alts : Array (Alt .pure × α))
  | ret (x : FVarId)
  | unreach (t : Expr)

def F.children {α : Type} : F α → List α
  | .let _ k => [k]
  | .fun _ b k | .jp _ b k => [b, k]
  | .cases _ alts => alts.toList.map (·.2)
  | .jmp .. | .ret _ | .unreach _ => []

@[inline] def F.seq {m : Type → Type} [Monad m] {α : Type} : F (m α) → m (F α)
  | .let d k => .let d <$> k
  | .fun d b k => do let b ← b; return .fun d b (← k)
  | .jp d b k => do let b ← b; return .jp d b (← k)
  | .jmp x as => pure (.jmp x as)
  | .cases c alts => .cases c <$> alts.mapM fun (a, k) => (a, ·) <$> k
  | .ret x => pure (.ret x)
  | .unreach t => pure (.unreach t)

def FunDecl.withValue (d : FunDecl .pure) (b : Code .pure) : FunDecl .pure :=
  match d with
  | .mk fv bn ps t _ => .mk fv bn ps t b

def Alt.withCode (a : Alt .pure) (k : Code .pure) : Alt .pure :=
  match a with
  | .alt n ps _ h => .alt n ps k h
  | .ctorAlt i _ h => .ctorAlt i k h
  | .default _ => .default k

def F.embed : F (Code .pure) → Code .pure
  | .let d k => .let d k
  | .fun d b k => .fun (FunDecl.withValue d b) k
  | .jp d b k => .jp (FunDecl.withValue d b) k
  | .jmp x as => .jmp x as
  | .cases c alts => .cases ⟨c.typeName, c.resultType, c.discr, alts.map fun (a, k) => Alt.withCode a k⟩
  | .ret x => .return x
  | .unreach t => .unreach t

@[specialize] def walk {ρ γ : Type} (s : ρ → Code .pure → F (ρ → γ) → γ) (r : ρ) (c : Code .pure) : γ :=
  match c with
  | .let d k => s r c (.let d (walk s · k))
  | .fun d k _ => s r c (.fun d (walk s · d.value) (walk s · k))
  | .jp d k => s r c (.jp d (walk s · d.value) (walk s · k))
  | .jmp x as => s r c (.jmp x as)
  | .cases cs => s r c (.cases cs (cs.alts.attach.map fun ⟨a, _⟩ => (a, (walk s · a.getCode))))
  | .return x => s r c (.ret x)
  | .unreach t => s r c (.unreach t)
  | .oset _ _ _ _ h | .uset _ _ _ _ h | .sset _ _ _ _ _ _ h | .setTag _ _ _ h | .inc _ _ _ _ _ h | .dec _ _ _ _ _ _ h | .del _ _ h => nomatch h
termination_by sizeOf c
decreasing_by all_goals first | decreasing_trivial | (simp; omega)

@[inline] def F.map {α β : Type} (f : α → β) : F α → F β
  | .let d k => .let d (f k)
  | .fun d b k => .fun d (f b) (f k)
  | .jp d b k => .jp d (f b) (f k)
  | .jmp x as => .jmp x as
  | .cases c alts => .cases c (alts.map fun (a, k) => (a, f k))
  | .ret x => .ret x
  | .unreach t => .unreach t

@[inline] def walkP {ρ γ : Type} (s : ρ → Code .pure → F (Code .pure × (ρ → γ)) → γ) (r : ρ) (c : Code .pure) : γ :=
  (walk (ρ := Unit) (γ := Code .pure × (ρ → γ)) (fun _ c fc => (c, fun r => s r c (fc.map (· ())))) () c).2 r

section
variable {ρ γ : Type} (s : ρ → Code .pure → F (Code .pure × (ρ → γ)) → γ) (r : ρ)

end

@[inline] def para {γ : Type} (s : Code .pure → F γ → γ) (c : Code .pure) : γ :=
  walk (ρ := Unit) (fun _ c fc => s c (match fc with
    | .let d k => .let d (k ())
    | .fun d b k => .fun d (b ()) (k ())
    | .jp d b k => .jp d (b ()) (k ())
    | .jmp x as => .jmp x as
    | .cases cs alts => .cases cs (alts.map fun (a, k) => (a, k ()))
    | .ret x => .ret x
    | .unreach t => .unreach t)) () c

@[inline] def foldM {m : Type → Type} [Monad m] {β : Type} (f : β → Code .pure → m β) (b : β) (c : Code .pure) : m β :=
  walk (ρ := β) (γ := m β) (fun b c fc => do
    let b ← f b c
    match fc with
    | .let _ k => k b
    | .fun _ bd k | .jp _ bd k => k (← bd b)
    | .cases _ alts => alts.foldlM (fun b (_, a) => a b) b
    | .jmp .. | .ret _ | .unreach _ => pure b) b c

@[inline] def fold {β : Type} (f : β → Code .pure → β) (b : β) (c : Code .pure) : β :=
  Id.run (foldM (m := Id) (fun b c => pure (f b c)) b c)

@[inline] def any (p : Code .pure → Bool) (c : Code .pure) : Bool :=
  para (fun c fc => p c || fc.children.any id) c

@[inline] def rewriteM {m : Type → Type} [Monad m] (node : Code .pure → F (Code .pure) → m (Code .pure)) (c : Code .pure) : m (Code .pure) :=
  para (fun c fc => do node c (← fc.seq)) c

@[inline] def rewrite (node : Code .pure → F (Code .pure) → Code .pure) (c : Code .pure) : Code .pure :=
  para node c

@[inline] def mapLetsM {m : Type → Type} [Monad m] (g : LetDecl .pure → Code .pure → m (Code .pure)) (c : Code .pure) : m (Code .pure) :=
  rewriteM (fun _ fc => match fc with
    | .let d k => g d k
    | fc@(.fun ..) | fc@(.jp ..) | fc@(.jmp ..) | fc@(.cases ..) | fc@(.ret _) | fc@(.unreach _) => pure fc.embed) c

@[inline] def mapLets (g : LetDecl .pure → Code .pure → Code .pure) (c : Code .pure) : Code .pure :=
  Id.run (mapLetsM (m := Id) (fun d k => pure (g d k)) c)

end Hpl.Lcnf
