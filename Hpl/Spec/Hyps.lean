module

public import Hpl.Spec.Interp
public import Hpl.Spec.Ren
public import Hpl.Spec.Fuse
public import Hpl.Spec.Hoist
public import Hpl.Spec.Oracle

public section

namespace Hpl.Pass.Total
open Hpl Hpl.Interp Hpl.Pass Hpl.Pass.Ren

def fixc (μ : Nat → Option Val) (i : Nat) (c : Cell) : Cell :=
  match c.obj, μ i with
  | .mref _, some w => { c with obj := .mref w }
  | _, _ => c

def sur (p : Array String) (o : String) (μ : Nat → Option Val) (κ : Std.HashMap Lean.Name Val) (st : St) : St :=
  { st with panics := p, out := o, consts := κ, heap := st.heap.mapIdx (fixc μ) }

def Comm {α : Type} (m : M α) : Prop :=
  ∀ p o μ κ st v s1, m.run st = .ok (v, s1) → m.run (sur p o μ κ st) = .ok (v, sur p o μ κ s1)

def Appends {α : Type} (m : M α) : Prop :=
  ∀ st v s1, m.run st = .ok (v, s1) →
    (∃ cs : Array Cell, s1.heap = st.heap ++ cs) ∧ s1.panics = st.panics ∧ s1.out = st.out ∧ s1.consts = st.consts

structure Tot {α : Type} (m : M α) : Prop where
  comm : Comm m
  app : Appends m

structure TotalSpec (cx : Ctx) (tp : Std.HashSet Lean.Name) : Prop where
  prim : ∀ n d env t f xs, Fuse.totalExpr tp (.prim f xs) = true → Tot (expr n cx d env t (.prim f xs))
  box : ∀ n ty v, Tot (boxU n cx ty v)
  unbox : ∀ n ty v, Tot (unboxU n cx ty v)

end Hpl.Pass.Total

namespace Hpl.Pass.Unshare
open Hpl Hpl.Interp Hpl.Pass.Ren

structure EmptyHyp (cx : Ctx) : Prop where
  route : ∀ f : Lean.Name, Prim.op? f = some (.arr .arr .mkEmpty) → ∃ e : ExtFn,
    cx.exts[f]? = some e ∧ (e.kind matches .const .. | .static ..) = false ∧ e.int = false ∧
    cx.decls[e.name]? = none ∧ cx.raw[e.name]? = none ∧ cx.prims[e.name]? = some (fun _ _ => alloc (.arr #[]))

end Hpl.Pass.Unshare

namespace Hpl.Pass.RevPrefixP
open Hpl Hpl.Interp Hpl.Pass Hpl.RevPrefix

def ArrV (h : Array Cell) (v : Val) (xs : Array Val) : Prop :=
  ∃ r c, v = .ref r ∧ h[r]? = some c ∧ c.freed = false ∧ (c.obj = .arr xs ∨ ∃ e, c.obj = .sarr e xs)

def NatB (v : Val) (l : Nat) : Prop := v = .box l ∨ ((∃ r, v = .ref r) ∧ 2 ^ 63 ≤ l)

def IsSlice (f : Lean.Name) (ys : List Var) : Prop :=
  f ∈ slicePrims ∧ ∃ r, Prim.row? f = some r ∧ ys.length = (r.layout f).length

def ExprArr (h : Array Cell) (env : Env) (f : Lean.Name) (ys : List Var) (vs : List Val) : Prop :=
  ∃ r, Prim.row? f = some r ∧ ys.length = (r.layout f).length ∧
    let arg (k : Prim.Role) : Option Var := ((r.layout f).idxOf? k).bind (ys[·]?)
    match r.op with
    | .arr .arr .extract => ∃ a lo hi va xs vl vh l u, arg .arr = some a ∧ arg .idx = some lo ∧ arg .idx2 = some hi ∧
        env[a]? = some va ∧ ArrV h va xs ∧ xs.size < 2 ^ 63 ∧ env[lo]? = some vl ∧
        NatB vl l ∧ env[hi]? = some vh ∧ NatB vh u ∧ vs = (xs.extract l u).toList
    | .arr .arr .reverse => ∃ y vy xs, arg .arr = some y ∧ env[y]? = some vy ∧ ArrV h vy xs ∧ vs = xs.toList.reverse
    | .arr .arr .append => ∃ y z vy vz xs zs, arg .arr = some y ∧ arg .arr2 = some z ∧ env[y]? = some vy ∧ ArrV h vy xs ∧
        env[z]? = some vz ∧ ArrV h vz zs ∧ vs = xs.toList ++ zs.toList
    | .arr .arr .push => ∃ y w vy xs vw, arg .arr = some y ∧ arg .val = some w ∧ env[y]? = some vy ∧ ArrV h vy xs ∧
        env[w]? = some vw ∧ vs = xs.toList ++ [vw]
    | _ => False

structure ArrSpec (cx : Ctx) : Prop where
  slice : ∀ n d env t f (ys : List Operand) st v st', IsSlice f (ys.map (·.var)) → (expr n cx d env t (.prim f ys)).run st = .ok (v, st') →
    ∃ vs, ExprArr st.heap env f (ys.map (·.var)) vs ∧ v = .ref st.heap.size ∧
      st' = { st with heap := st.heap.push { obj := .arr vs.toArray }, steps := st'.steps } ∧
      st'.steps + (Obj.arr vs.toArray).cost ≤ st.steps
  pure : ∀ n d env t f ys st v st', f ∈ slicePrims → (expr n cx d env t (.prim f ys)).run st = .ok (v, st') →
    ∃ o, v = .ref st.heap.size ∧ st' = { st with heap := st.heap.push { obj := o }, steps := st'.steps } ∧
      st'.steps ≤ st.steps

end Hpl.Pass.RevPrefixP

namespace Hpl.Pass.RevPrefixP
open Hpl Hpl.Interp Hpl.Pass Hpl.Oracle

def Route (cx : Ctx) (f : Lean.Name) (P : Prim) : Prop :=
  ∃ e : ExtFn, cx.exts[f]? = some e ∧ (e.kind matches .const .. | .static ..) = false ∧ e.int = false ∧
    cx.decls[e.name]? = none ∧ cx.raw[e.name]? = none ∧ cx.prims[e.name]? = some P

structure GetHyp (cx : Ctx) : Prop where
  bang : ∀ f, Prim.nameOf? (.arr .arr .get!) = some f → Route cx f (getBangPrim f)
  int : ∀ f a i, Prim.nameOf? (.arr .arr .get) = some f → Prim.arg? f .arr = some a → Prim.arg? f .idx = some i →
    Route cx f (ugetPrim f a i false)

end Hpl.Pass.RevPrefixP
