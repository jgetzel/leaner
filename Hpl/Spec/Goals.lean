module

public import Hpl.Spec.Pipeline
public import Hpl.Spec.Hyps
public import Hpl.Spec.Sem
public import Hpl.Spec.C
public import Hpl.Spec.Lib

public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass Hpl.Pipeline

structure LeanSide where
  aux : Std.HashMap Name Decl
  exts : Std.HashMap Name ExtFn
  lean : Std.HashMap Name Prim
  entries : Name → Prop
  args : Name → List OV → Prop

def LeanSide.prims (L : LeanSide) : Std.HashMap Name Prim := primsOf L.lean

def Snap.at (tr : Array Snap) (i : Nat) : Snap := tr[i]?.getD { name := "", prog := { decls := [] } }

def LeanSide.base (L : LeanSide) (ds : Std.HashMap Name Decl) : Ctx :=
  { decls := ds, aux := L.aux, exts := L.exts, prims := L.prims, raw := rawTab }

def LeanSide.Clean (L : LeanSide) (ds : Std.HashMap Name Decl) : Prop :=
  ∀ (f : Name) (e : ExtFn), L.exts[f]? = some e → ds[e.name]? = none

def LeanSide.Has (L : LeanSide) (fs : List Name) : Prop := ∀ f ∈ fs, (L.exts[f]?).isSome

structure LeanOk (L : LeanSide) : Prop where
  mono : ∀ (n : Name) (p : Prim), L.lean[n]? = some p → PrimOk p
  ren : ∀ ds, Ren.RenAssumed (L.base ds)
  prim : ∀ ds, L.Clean ds → PrimSpec (L.base ds)
  arr : ∀ ds, L.Clean ds → RevPrefixP.ArrSpec (L.base ds)
  empty : ∀ ds, L.Clean ds → L.Has (Prim.names (· == .arr .arr .mkEmpty)) → Unshare.EmptyHyp (L.base ds)
  get : ∀ ds, L.Clean ds → L.Has (Prim.namesOf [.arr .arr .get!, .arr .arr .get]) → RevPrefixP.GetHyp (L.base ds)

structure FactsOk (c : Cfg) (L : LeanSide) (p0 : Program) : Prop where
  total : ∀ ds (exts : List ExtFn), L.Clean ds → Total.TotalSpec (L.base ds) (Fuse.totalPrims exts fun n => (c.facts.get n).total)
  div : ∀ f args, (∃ d ∈ p0.decls, d.name = f) → c.facts.mayDiverge f = false →
    ∃ s n, (run (L.base (declMap p0.decls)) f args s n).result ≠ .error .fuel
  locals : ∀ f, L.entries f → c.facts.locals.contains f = true

structure Admitted (c : Cfg) (L : LeanSide) (p0 : Program) : Prop where
  lean : LeanOk L
  facts : FactsOk c L p0
  aux : ∀ d ∈ p0.decls, L.aux[d.name]? = some d
  entries : ∀ f, L.entries f → ∃ d ∈ p0.decls, d.name = f ∧ d.internal = false

def NoBug (r : Run) : Prop := ∀ w, r.result ≠ .error (.bug w)

def SemSafe (E : Name → Prop) (A : Name → List OV → Prop) (sem : Sem.Cx) : Prop :=
  ∀ f args s n, E f → A f args → NoBug (Sem.run sem f args s n)

def Safe (E : Name → Prop) (A : Name → List OV → Prop) (cx : Ctx) : Prop :=
  ∀ f args s n, E f → A f args → NoBug (run cx f args s n)

def SemRefines (E : Name → Prop) (A : Name → List OV → Prop) (sem : Sem.Cx) (cx : Ctx) : Prop :=
  ∀ f args s n, E f → A f args → (Sem.run sem f args s n).result matches .ok _ →
    ∃ s' n', obs cx (run cx f args s' n') = Sem.obs (Sem.run sem f args s n)

abbrev ImportCore := Sem.Facts → Sem.LDecl → Except String (Decl × List ExtFn)

def ImportKeeps (core : ImportCore) : Prop :=
  ∀ (facts : Sem.Facts) (L : LeanSide) (ds : List Sem.LDecl) (out : List (Decl × List ExtFn)),
    (∀ d ∈ ds, facts.body d.name = some d) → ds.mapM (core facts) = .ok out →
    let p := out.map (·.1)
    let exts := out.foldl (fun m (_, es) => es.foldl (fun m e => m.insert e.name e) m) L.exts
    let sem := Sem.initialise { facts, prims := L.prims, raw := rawTab }
    let cx := initialise { decls := declMap p, aux := declMap p, exts, prims := L.prims, raw := rawTab }
    SemRefines L.entries L.args sem cx ∧ (SemSafe L.entries L.args sem → Safe L.entries L.args cx)

def KeepsDivergence (E : Name → Prop) (A : Name → List OV → Prop) (cx cx' : Ctx) : Prop :=
  ∀ f args, E f → A f args → (∀ s n, (run cx f args s n).result = .error .fuel) →
    ∀ s n, ¬ (run cx' f args s n).result matches .ok _

def RefinesPanics (E : Name → Prop) (A : Name → List OV → Prop) (cx cx' : Ctx) : Prop :=
  ∀ f args s n, E f → A f args → (run cx f args s n).result matches .ok _ →
    ∃ s' n', (run cx' f args s' n').result = (run cx f args s n).result ∧ (run cx' f args s' n').panics = (run cx f args s n).panics

def withErased : List ExtParam → List Val → List Val
  | [], vs => vs
  | p :: ps, vs => if p.erased then .box 0 :: withErased ps vs else match vs with
    | v :: vs => v :: withErased ps vs
    | [] => []

def rtOf (cx : Ctx) (q : Program) : C.Rt := fun f =>
  (q.exts.find? (·.name == f)).map fun e fuel vs => callExt fuel cx e (withErased e.params vs)

def entryOf (symOf : Name → Except String String) (q : Program) (f : Name) : Option (String × List Bool) := do
  let d ← q.decls.find? (·.name == f)
  let s ← (symOf f).toOption
  return (s, d.params.map fun (x, _) => d.borrowed.contains x)

def CRefines (E : Name → Prop) (A : Name → List OV → Prop) (cx : Ctx) (rt : C.Rt) (items : List C.Item)
    (entry : Name → Option (String × List Bool)) : Prop :=
  ∀ f args, E f → A f args → ∃ sym bs, entry f = some (sym, bs) ∧
    ((∀ s n, NoBug (run cx f args s n)) → ∀ steps fuel e,
      (C.run (C.Item.fns items) rt cx.heap0 cx.consts0 sym bs args steps fuel).result = .error e →
      e = .fuel ∨ ∃ w, e = .refused w) ∧
    (∀ s n, (run cx f args s n).result matches .ok _ → ∃ s' n',
      (C.run (C.Item.fns items) rt cx.heap0 cx.consts0 sym bs args s' n').obs =
        ((run cx f args s n).result.toOption, (run cx f args s n).panics.size, (run cx f args s n).out, (run cx f args s n).leaked))

end Hpl.Goals
