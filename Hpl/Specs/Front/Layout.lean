module

public import Hpl.Driver.TyCheck
public import Hpl.Front.Import.Layout
public import Hpl.Front.Import.Program
public import Hpl.Front.Layout.Table

@[expose] public section

namespace Hpl

def Ty.structs : Ty → List (Ty.Key × Rec)
  | .struct k r => (k, r) :: r.fields.attach.flatMap fun ⟨p, _⟩ => Ty.structs p.2
  | .arr e => Ty.structs e
  | _ => catchall% []

namespace Layout

def Built (r : Rec) : Prop :=
  (∃ c fs a ps, r = Layout.structRec c fs a ps) ∨ (∃ fs, r = Layout.fixedRec fs) ∨
    (∃ c fs ps, r = Layout.leanRec c fs ps) ∨ (∃ c fs ps, r = Layout.hplRec c fs ps)

def RecOk (k : Ty.Key) (r : Rec) : Prop :=
  Built r ∧ ((∃ n e, k = .fixed n e) ↔ r.lean = .array)

def TyOk (t : Ty) : Prop := ∀ p ∈ t.structs, RecOk p.1 p.2

def Coherent (ts : List Ty) : Prop :=
  ∀ p ∈ ts.flatMap Ty.structs, ∀ q ∈ ts.flatMap Ty.structs, p.1 = q.1 → p.2.order = q.2.order ∧ p.2.planar = q.2.planar

def AdtOk (k : Ty.Key) (a : AdtInfo) : Prop :=
  a.name = k ∧ ∀ c ∈ a.ctors, Built c ∧ (∃ i, c.lean = .ctor i) ∧ ∀ f ∈ c.fields, TyOk f.2

def stateTys (s : Import.Layout.State) : List Ty :=
  (match s.memo with | some m => m.toList.filterMap (·.2.1) | none => []) ++
    s.adts.toList.flatMap fun (_, a) => a.ctors.flatMap fun c => c.fields.map (·.2)

def StateOk (s : Import.Layout.State) : Prop :=
  (∀ t ∈ stateTys s, TyOk t) ∧ (∀ (k : Ty.Key) (a : AdtInfo), s.adts[k]? = some a → AdtOk k a) ∧ Coherent (stateTys s)

def Grows (s s' : Import.Layout.State) : Prop :=
  (∀ (k : Ty.Key) (a : AdtInfo), s.adts[k]? = some a → s'.adts[k]? = some a) ∧ s'.memo.isSome = s.memo.isSome ∧
    (∀ m m' e, s.memo = some m → s'.memo = some m' → m.contains e = true → m'.contains e = true) ∧
    (∀ k, s.exprs.contains k = true → s'.exprs.contains k = true) ∧ s'.unboxedMiss = s.unboxedMiss

def Sub (f g : Import.Layout.Facts) : Prop :=
  (∀ (k : Lean.Expr) v, f.tys[k]? = some v → g.tys[k]? = some v) ∧ (∀ (k : Lean.Name) v, f.trivial[k]? = some v → g.trivial[k]? = some v) ∧
    (∀ (k : Lean.Name) v, f.inds[k]? = some v → g.inds[k]? = some v) ∧ (∀ (k : Lean.Name) v, f.ctors[k]? = some v → g.ctors[k]? = some v) ∧
    (∀ (k : Lean.Expr × Lean.Name) v, f.fields[k]? = some v → g.fields[k]? = some v) ∧ (∀ (k : Lean.Name) v, f.binders[k]? = some v → g.binders[k]? = some v) ∧
    (∀ (k : Lean.Name) v, f.recHolders[k]? = some v → g.recHolders[k]? = some v) ∧
    (∀ (k : Lean.Name) v, f.params[k]? = some v → g.params[k]? = some v)

inductive Reach (cAbi : Lean.Name → Bool) (F : Import.Layout.Facts) : Import.Layout.State → Prop
  | start {s : Import.Layout.State} : s.adts.isEmpty = true → s.memo.all (·.isEmpty) = true → Reach cAbi F s
  | step {s : Import.Layout.State} {i : Import.Layout.Inputs} {f : Import.Layout.Facts} (a : Import.Layout.Ask) :
      Reach cAbi F s → i.cAbi = cAbi → Sub f F → Reach cAbi F (Import.Layout.decide i f s a).2

def programRoots (p : Program) : List Ty := TyCheck.programRoots p ++ TyCheck.cRoots p

def ProgramOk (p : Program) : Prop :=
  (∀ t ∈ programRoots p, TyOk t) ∧ Coherent (programRoots p) ∧ ∀ a ∈ p.adts, AdtOk a.name a

inductive OfReach (cx : Ctx) : Memo → Prop
  | start : OfReach cx {}
  | step {m : Memo} (t : Lean.Expr) : OfReach cx m → OfReach cx (layoutOf cx m t).2

def ObjectsFirst (a : AdtInfo) : Prop :=
  ∀ c ∈ a.ctors, c.order = .hpl → ∀ f ∈ c.placed, (f.ty.isObj = true ↔ ∃ i, f.ours = .obj i ∧ i < c.place.1.objs)

def MemoOk (m : Memo) : Prop :=
  (∀ (t : Lean.Expr) (e : Entry) (ty : Ty), m.entries[t]? = some e → e.lay = some ty → TyOk ty) ∧
  (∀ (k : Ty.Key) (a : AdtInfo), m.adts[k]? = some a → AdtOk k a ∧ ObjectsFirst a) ∧
  Coherent (m.entries.toList.filterMap (·.2.lay))

end Layout

def LayoutTableSpec : Prop :=
  ∀ (t : Layout.Table) (n : Nat) (e : Ty), t.tgt = .lp64 → t.pol.elemBytes = Ty.byValueMax →
    t.fixedOk n e = Ty.fixedOk t.adts n e

end Hpl
