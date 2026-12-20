module

public import Hpl.Sem.Lib
public import Hpl.Front.PrimSym
public import Hpl.Spec.PassCache
public import Hpl.Spec.Oracle
public import Hpl.Spec.Ren
public import Hpl.Spec.Interp

public section

namespace Hpl.Goals
open Lean Hpl Hpl.Driver Hpl.Interp Hpl.Pass

open Hpl.Oracle Hpl.Interp.Prims in
def rawTab : Std.HashMap Name RawPrim :=
  refPrims.foldl (fun m (n, p) => m.insert n p) {}

open Hpl.Oracle in
def primsOf (lean : Std.HashMap Name Prim) : Std.HashMap Name Prim :=
  (handPrims.foldl (fun m (n, p) => m.insert n p) lean).filter fun n _ => !rawTab.contains n

def primsIn (exts : Std.HashMap Name ExtFn) (lean : Std.HashMap Name Prim) : Std.HashMap Name Prim :=
  (primsOf lean).filter fun n _ => exts.contains n ||
    exts.toList.any fun (_, e) => match e.kind with | .standard c => Lean.Name.mkSimple c == n | _ => false

def noApply : Val → List Val → M Val := fun _ _ => refuse "apply in the judge"

def sameVal : Val → Val → Bool
  | .int a, .int b => a == b
  | .f64 a, .f64 b => a.toBits == b.toBits
  | .f32 a, .f32 b => a.toBits == b.toBits
  | .iw a, .iw b => a == b
  | .box a, .box b => a == b
  | .ref a, .ref b => a == b
  | .struct fs, .struct gs => fs.size == gs.size && (fs.attach.zip gs).all fun (⟨v, _⟩, w) => sameVal v w
  | .sum t fs, .sum u gs => t == u && fs.size == gs.size && (fs.attach.zip gs).all fun (⟨v, _⟩, w) => sameVal v w
  | _, _ => false
termination_by v => v
decreasing_by all_goals (have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

def sameConsts (k k' : Std.HashMap Name Val) : Bool :=
  k.size == k'.size && k.toList.all fun (n, v) => (k'[n]?).any (sameVal v)

def sealed (p : Prim) : Prim := fun _ args => do
  let k ← (·.consts) <$> get
  let v ← p noApply args
  unless sameConsts k (← get).consts do refuse "a library prim wrote consts"
  return v

def libOf (lib : LibTable) (body : Name → Bool) (exts : Std.HashMap Name ExtFn) : Std.HashMap Name Prim :=
  exts.fold (fun m n e => match lib.prim e.name e.params.length with
    | some (p, sized) => if sized && body n then m else m.insert n (sealed p)
    | none => m) {}

def libm : List String := libmSyms

def markLinear : List String := markLinearSyms

def denied (s : String) (e? : Option ExtFn) : Bool :=
  (["IO.", "EIO.", "BaseIO.", "System.Platform.", "dbg", "unsafeBaseIO", "unsafeIO", "unsafeEIO"].any (s.startsWith ·) &&
    s != "System.Platform.getNumBits" && s != "System.Platform.numBits") ||
  ["ptrAddrUnsafe", "withPtrAddrUnsafe", "ptrEq", "ptrEqList", "withPtrEqUnsafe", "ST.Prim.Ref.ptrEq"].contains s ||
  match e? with
  | some { kind := .standard c, .. } => libm.contains c || markLinear.contains c
  | _ => false

def deniedName (n : Name) (e? : Option ExtFn) : Bool := denied n.toString e? || [``Thunk.mk, ``Thunk.get, ``Thunk.pure].contains n

def deny (refuseName : Name → Option ExtFn → Bool) (initC keep : Name → Bool) (extra : List Name) (exts : Std.HashMap Name ExtFn)
    (aux : Std.HashMap Name Decl) (raw : Std.HashMap Name RawPrim) (prims : Std.HashMap Name Prim) :
    Std.HashMap Name Decl × Std.HashMap Name RawPrim × Std.HashMap Name Prim := Id.run do
  let mut aux := aux
  let mut raw := raw
  let mut prims := prims
  for n in extra ++ aux.toList.map (·.1) ++ exts.toList.map (·.1) ++ prims.toList.map (·.1) ++ raw.toList.map (·.1) do
    let initC := initC n
    if (refuseName n exts[n]? || initC) && !keep n then
      aux := aux.erase n
      let why := if initC then s!"reads `{n}`, filled by an [init] declaration" else s!"calls `{n}`"
      raw := raw.insert n fun _ _ _ => refuse s!"denied: {why}"
      prims := prims.insert n fun _ _ => refuse s!"denied: {why}"
  return (aux, raw, prims)

def judgeExts (pre : Pre) (p : Program) : Std.HashMap Name ExtFn :=
  ((p.addExts pre.bakeExts).addExtDefaults pre.helperExts).extMap

def judgeCx0 (lib : LibTable) (pre : Pre) (facts : PassCache.Facts) (p0 : List Decl) (p : Program) (refuse : Name → Option ExtFn → Bool := deniedName) (raw0 : Std.HashMap Name RawPrim := rawTab) : Ctx :=
  let ix := facts.index
  let exts := judgeExts pre p
  let aux0 : Std.HashMap Name Decl := pre.bakeAux.foldl (fun m d => m.insert d.name d) {}
  let inits := facts.tab.filterMap fun (n, f) => if f.init then some n else none
  let denied n := refuse n exts[n]? || ix.init n
  let body n := (aux0.contains n && !denied n) || p0.any (·.name == n)
  let (aux, raw, prims) := deny refuse (fun n => ix.init n) (fun _ => false) inits exts aux0 raw0
    (primsIn exts (libOf lib body exts))
  { decls := p.declMap, aux := p0.foldl (fun m d => m.insert d.name d) aux, exts, adts := p.adtMap, prims, raw }

def lateHoleObj : Obj → Bool
  | .nat n => n < 2 ^ 63
  | _ => false

def persistsHoleFree (h : Array Cell) (a0 : Nat) : Bool :=
  (h.extract a0 h.size).all fun c => c.freed || (!lateHoleObj c.obj && !c.obj.children.any Val.isHole)

def localRefs (n0 : Nat) (raw : Std.HashMap Name RawPrim) : Std.HashMap Name RawPrim :=
  [``ST.Prim.Ref.get, ``ST.Prim.Ref.swap, ``ST.Prim.Ref.take, ``ST.Prim.Ref.put].foldl (fun m n => match raw[n]? with
    | some p => m.insert n fun counted call args => do
        unless (match args[2]? with | some (Val.ref a) => n0 ≤ a | _ => true : Bool) do refuse s!"{n}: a ref not allocated in this run"
        p counted call args
    | none => m) raw

def cleanInit (cx : Ctx) (steps : Nat := 1000000) (fuel : Nat := 100000000) : Array Cell × Std.HashMap Name Val := Id.run do
  let mut st : St := { heap := cx.heap0, consts := cx.consts0 }
  for n in constNames cx do
    if st.consts.contains n then continue
    let cxn := initCx { cx with raw := localRefs st.heap.size cx.raw }
    if let .ok (_, st') := (constVal fuel cxn n).run { st with steps } then
      let h := freeFrom st.heap.size st'.heap
      if st'.panics == st.panics && st'.out == st.out && persistsHoleFree h st.heap.size &&
          st'.consts.toList.all (fun (k, w) => st.consts.contains k || !w.isHole) then
        st := { st' with heap := h }
  return (st.heap, st.consts)

def withInit (cx : Ctx) : Ctx :=
  let (heap0, consts0) := cleanInit cx
  { cx with heap0, consts0, raw := localRefs heap0.size cx.raw }

def judgeCx (lib : LibTable) (pre : Pre) (facts : PassCache.Facts) (p0 : List Decl) (p : Program) : Ctx :=
  withInit (judgeCx0 lib pre facts p0 p)

inductive Via where
  | decl (d : Decl) | static | raw (p : RawPrim) | int (p : Prim) | prim (p : Prim) | aux (d : Decl) | none

def via.viaRest (cx : Ctx) (e : ExtFn) : Via :=
  match cx.raw[e.name]? with
  | some p => .raw p
  | none =>
    match (if e.int then (match e.kind with | .standard _ => intPrim cx e.name | _ => none) else none) with
    | some p => .int p
    | none =>
      match cx.prims[e.name]? <|> (match e.kind with | .standard c => cx.prims[Lean.Name.mkSimple c]? | _ => none) with
      | some p => .prim p
      | none => match cx.aux[e.name]? with
        | some d => .aux d
        | none => .none

def via (cx : Ctx) (e : ExtFn) : Via :=
  match e.kind with
  | .static .. => .static
  | .const .. => match cx.prims[e.name]?, cx.aux[e.name]? with
    | some p, _ => .prim p
    | none, some d => .aux d
    | none, none => .none
  | .standard .. | .inline .. | .lean .. | .hpl .. | .cffi .. =>
    match cx.decls[e.name]? with
    | some d => if !d.internal then .decl d else via.viaRest cx e
    | none => via.viaRest cx e

def auxMode (cx : Ctx) : Ctx := { cx with decls := cx.aux, keys := cx.auxKeys, counted := false, intWord := false, casts := none }

open Hpl.Pass.Ren in
def Up (n0 : Nat) (ι : Nat → Nat) (st st' : St) : Prop :=
  (∀ a b, a < st.heap.size → b < st.heap.size → ι a = ι b → a = b) ∧
  ∀ a c, st.heap[a]? = some c → c.freed = false →
    ∃ c', st'.heap[ι a]? = some c' ∧ c'.freed = false ∧
      (c'.obj = oren ι c.obj ∨ (a < n0 ∧ (∃ w, c.obj = .mref w) ∧ ∃ w', c'.obj = .mref w'))

open Hpl.Pass.Ren in
def PrimUp (p q : Prim) : Prop :=
  ∀ n0 ι args st st' v s1, Up n0 ι st st' → (p noApply args).run st = .ok (v, s1) →
    s1.panics = st.panics → s1.out = st.out →
    (∃ cs, s1.heap = st.heap ++ cs) ∧
    ∀ ap', ∃ j ι' s1', (q ap' (args.map (ren ι))).run (st'.up j) = .ok (ren ι' v, s1') ∧
      Ext ι ι' st.heap.size ∧ Up n0 ι' s1 s1' ∧ (∃ cs, s1'.heap = st'.heap ++ cs) ∧
      s1'.panics = st'.panics ∧ s1'.out = st'.out ∧ ∀ (k : Name) (w : Val), st'.consts[k]? = some w → s1'.consts[k]? = some w

def Refuses (p : Prim) : Prop := ∀ ap args st v s, (p ap args).run st ≠ .ok (v, s)

end Hpl.Goals
