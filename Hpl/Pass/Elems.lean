module

import Gear.Fix
import Gear.Graph
public import Hpl.Pass.Linkage
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Front.Analysis
import Hpl.Front.IRUtil
import Hpl.Pass.Unbox.Facts
import Gear.Dedup
public import Hpl.Front.AbiLayout
import Hpl.Pass.Narrow.Range
import Hpl.Pass.Narrow.Spec
open Gear

public section

namespace Hpl.Elems
open Std (HashMap HashSet)

abbrev Key := Lean.Name × Nat × Nat × Nat × Nat

def Key.cidx (k : Key) : Nat := k.2.1
def Key.size (k : Key) : Nat := k.2.2.1

inductive Need where
  | arr (i : Nat)
  | sc (i : Nat)
  deriving BEq, Hashable, Repr, Inhabited

abbrev Deps := List Need

def union (a b : Deps) : Deps := dedup (a ++ b)

abbrev Path := List Nat

inductive Len where
  | k (n : Nat)
  | p (i : Nat)
  | top
  deriving BEq, Hashable, Repr, Inhabited

def Len.closed (pl : Path × Len) : Bool := pl.2 matches .k _ | .top

def Len.and : Len → Len → Len
  | .top, _ | _, .top => .top
  | .k n, _ | .p _, .k n => .k n
  | .p i, .p _ => .p i

inductive Val where
  | mk (top : Bool) (arr : Option Deps) (sc : Option Deps) (made : Option (List Key × Deps)) (len : Option Len) (kids : List (Nat × Val))
  deriving Inhabited

mutual
def Val.beq : Val → Val → Bool
  | .mk t a s m l ks, .mk t' a' s' m' l' ks' => t == t' && a == a' && s == s' && m == m' && l == l' && Val.beqKids ks ks'
def Val.beqKids : List (Nat × Val) → List (Nat × Val) → Bool
  | [], [] => true
  | (i, v) :: ks, (j, w) :: ls => i == j && Val.beq v w && Val.beqKids ks ls
  | _, _ => false
end

instance : BEq Val := ⟨Val.beq⟩

def Val.empty : Val := .mk false none none none none []

instance : EmptyCollection Val := ⟨Val.empty⟩

def Val.isEmpty : Val → Bool
  | .mk false none none none none [] => true
  | _ => false

def Val.kids : Val → List (Nat × Val)
  | .mk _ _ _ _ _ ks => ks

def Val.kid (v : Val) (i : Nat) : Val := ((v.kids.find? (·.1 == i)).map (·.2)).getD .empty

def Val.leaf (arr : Option Deps := none) (sc : Option Deps := none) (made : Option (List Key × Deps) := none) : Val :=
  .mk false arr sc made none []

def Val.top : Val := .mk true none none none none []

def Val.rootTop : Val → Bool
  | .mk t .. => t

def Val.setArr (v : Val) (d : Option Deps) : Val := match v with
  | .mk t _ s m l ks => .mk t d s m l ks

def Val.setLen (v : Val) (l : Option Len) : Val := match v with
  | .mk t a s m _ ks => .mk t a s m l ks

mutual
def Val.hasTops : Val → Bool
  | .mk t _ _ _ _ ks => t || Val.hasTopsKids ks
def Val.hasTopsKids : List (Nat × Val) → Bool
  | [] => false
  | (_, v) :: ks => v.hasTops || Val.hasTopsKids ks
end

mutual
def Val.mapE (f : Option Deps → Option Deps) (g : Option (List Key × Deps) → Option (List Key × Deps)) (h : Option Len → Option Len) : Val → Val
  | .mk t a s m l ks => .mk t (f a) (f s) (g m) (h l) (Val.mapKids f g h ks)
def Val.mapKids (f : Option Deps → Option Deps) (g : Option (List Key × Deps) → Option (List Key × Deps)) (h : Option Len → Option Len) :
    List (Nat × Val) → List (Nat × Val)
  | [] => []
  | (i, v) :: ks =>
    let w := Val.mapE f g h v
    let rest := Val.mapKids f g h ks
    if w.isEmpty then rest else (i, w) :: rest
end

def Val.covers (v : Val) : Path → Bool
  | [] => v.rootTop
  | i :: q => v.rootTop || (v.kid i).covers q

def Val.look (v : Val) : Path → Option Val
  | [] => some v
  | i :: q => match v.kids.find? (·.1 == i) with
    | some (_, k) => k.look q
    | none => none

def Val.at (v : Val) (p : Path) : Option Deps := if v.covers p then some [] else (v.look p).bind fun | .mk _ a .. => a

def Val.self (v : Val) : Option Deps := v.at []

def Val.scAt (v : Val) (p : Path) : Option Deps := if v.covers p then some [] else (v.look p).bind fun | .mk _ _ s .. => s

def Val.scalar (v : Val) : Option Deps := v.scAt []

def Val.madeAt (v : Val) (p : Path) : Option (Option (List Key) × Deps) :=
  if v.covers p then some (none, []) else (v.look p).bind fun | .mk _ _ _ m .. => m.map fun (ks, d) => (some ks, d)

def Val.lenAt (v : Val) (p : Path) : Option Len := if v.covers p then some .top else (v.look p).bind fun | .mk _ _ _ _ l .. => l

def Val.ofFields (fs : List (Nat × Val)) : Val :=
  let sorted := (fs.filter fun (_, v) => !v.isEmpty).mergeSort fun a b => a.1 ≤ b.1
  .mk false none none none none (sorted.foldr (fun p acc => match acc with
    | q :: _ => if p.1 == q.1 then p :: acc.tail else p :: acc
    | [] => [p]) [])

def Val.mergeKids (onlyA onlyB : Val → Val) :
    (as bs : List (Nat × Val)) → ((a b : Val) → sizeOf a + sizeOf b < sizeOf as + sizeOf bs → Val) → List (Nat × Val)
  | [], bs, _ => bs.filterMap fun (i, v) => let w := onlyB v; if w.isEmpty then none else some (i, w)
  | as, [], _ => as.filterMap fun (i, v) => let w := onlyA v; if w.isEmpty then none else some (i, w)
  | (i, a) :: as, (j, b) :: bs, both =>
    if i == j then
      let w := both a b (by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)
      let rest := Val.mergeKids onlyA onlyB as bs fun x y h => both x y (by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)
      if w.isEmpty then rest else (i, w) :: rest
    else if i < j then
      let w := onlyA a
      let rest := Val.mergeKids onlyA onlyB as ((j, b) :: bs) fun x y h => both x y (by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at h ⊢; omega)
      if w.isEmpty then rest else (i, w) :: rest
    else
      let w := onlyB b
      let rest := Val.mergeKids onlyA onlyB ((i, a) :: as) bs fun x y h => both x y (by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at h ⊢; omega)
      if w.isEmpty then rest else (j, w) :: rest
termination_by as bs => sizeOf as + sizeOf bs

def Val.meet (a b : Val) : Val :=
  if a.rootTop then b else if b.rootTop then a else
  if a.isEmpty || b.isEmpty then .empty else
  match a, b with
  | .mk _ a1 s1 m1 l1 ks1, .mk _ a2 s2 m2 l2 ks2 =>
    let meetD (x y : Option Deps) := x.bind fun d => y.map (union d)
    let made := m1.bind fun (ks, d) => m2.map fun (ks', d') => (dedup (ks ++ ks'), union d d')
    let len := match l1, l2 with
      | some x, some y => if x == y || y == .top then some x else if x == .top then some y else none
      | _, _ => none
    let kids := Val.mergeKids (fun _ => .empty) (fun _ => .empty) ks1 ks2 fun x y _ => Val.meet x y
    .mk false (meetD a1 a2) (meetD s1 s2) made len kids
termination_by sizeOf a + sizeOf b
decreasing_by all_goals (simp only [Val.mk.sizeOf_spec] at *; omega)

def Val.and (a b : Val) : Val :=
  match a, b with
  | .mk t1 a1 s1 m1 l1 ks1, .mk t2 a2 s2 m2 l2 ks2 =>
    if t1 || t2 then .top else
    let andD (x y : Option Deps) : Option Deps := match x, y with
      | some d, some d' => some (if d'.isEmpty then [] else d)
      | some d, none => some d
      | none, y => y
    let made : Option (List Key × Deps) := match m1, m2 with
      | some (ks, d), some (ks', d') => some (ks.filter ks'.contains, union d d')
      | some m, none => some m
      | none, m => m
    let len : Option Len := match l1, l2 with
      | some l, some r => some (l.and r)
      | some l, none => some l
      | none, r => r
    let kids := Val.mergeKids id id ks1 ks2 fun x y _ => Val.and x y
    .mk false (andD a1 a2) (andD s1 s2) made len kids
termination_by sizeOf a + sizeOf b
decreasing_by all_goals (simp only [Val.mk.sizeOf_spec] at *; omega)

def Val.field (v : Val) (i : Nat) : Val := if v.rootTop then .top else v.kid i

def Val.closed (v : Val) : Val :=
  Val.mapE (fun d => d.filter (·.isEmpty)) (fun m => m.filter (·.2.isEmpty)) (fun l => l.filter fun l => l matches .k _ | .top) v

def Val.needing (v : Val) (d : Deps) : Val :=
  if d.isEmpty then v else
  Val.mapE (fun x => x.map (union · d)) (fun m => m.map fun (ks, d') => (ks, union d' d)) id v

def Val.ofTag (v : Val) (keep : Nat → Bool) : Val := match v with
  | .mk t a s m l ks => .mk t a s (m.map fun (ks', d) => (ks'.filter (keep ·.cidx), d)) l ks

def param (i : Nat) : Val := .mk false (some [.arr i]) (some [.sc i]) none (some (.p i)) []

def Val.atCall (s : Val) (vs : List Val) : Val :=
  let need (d : Deps) : Option Deps := d.foldlM (init := ([] : Deps)) fun acc n => match n with
    | .arr j => (vs[j]?.bind Val.self).map (union acc)
    | .sc j => (vs[j]?.bind Val.scalar).map (union acc)
  Val.mapE (fun x => x.bind need) (fun m => m.bind fun (ks, d) => (need d).map (ks, ·))
    (fun l => match l with
      | some (.p j) => (vs[j]?).bind (·.lenAt [])
      | l => l) s

inductive Cell where
  | pf (f : Lean.Name)
  | sum (f : Lean.Name)
  | field (key : Key × Nat)
  deriving BEq, Hashable

structure Observations where
  edges : HashMap (Nat × Nat) Nat := {}
  params : Nat := 0
  keys : Nat := 0
  outputs : Nat := 0
  deriving Inhabited

def Observations.extend (obs : Observations) (suffixes : List Nat) (i : Nat) : Observations × List Nat := Id.run do
  let mut edges := obs.edges
  let mut next := []
  for p in 0 :: suffixes do
    let child := edges.size + 1
    let (old, updated) := edges.getThenInsertIfNew? (p, i) child
    edges := updated
    next := old.getD child :: next
  return ({ obs with edges }, next)

def Observations.layout (adts : HashMap Ty.Key AdtInfo) (seen : List Ty.Key)
    (obs : Observations) (suffixes : List Nat) : Ty → Observations
  | .struct _ r => r.fields.attach.zipIdx.foldl (fun d (⟨(_, t), _⟩, i) =>
    let (d, next) := d.extend suffixes i
    d.layout adts seen next t) obs
  | .sum n =>
    if _hs : seen.contains n then obs else
    match _ha : adts[n]? with
    | some a => a.vals.zipIdx.foldl (fun d (ts, c) =>
      let (d, next) := d.extend suffixes c
      ts.zipIdx.foldl (fun d (t, i) =>
        let (d, fields) := d.extend next i
        d.layout adts (n :: seen) fields t) d) obs
    | none => obs
  | _ => catchall% obs
termination_by t => (unseen adts.keys seen, sizeOf t)
decreasing_by
  · apply Prod.Lex.right
    decreasing_trivial
  · apply Prod.Lex.left
    exact unseen_lt_keys _ha _hs

def Observations.add (adts : HashMap Ty.Key AdtInfo) (obs : Observations) (d : Decl) : Observations := Id.run do
  let addType (obs : Observations) (t : Place.TL) :=
    let obs := obs.layout adts [] [] t.lay
    match t.hint with | some ty => obs.layout adts [] [] ty | none => obs
  let obs := { obs with params := max obs.params d.formals.length, outputs := obs.outputs + 1 }
  let obs := d.foldBinders (fun obs _ => addType obs) (addType obs d.ret)
  let (result, _) := d.body.fold (fun (obs, ps) c => match c with
    | .let x _ _ (.var y) _ => (obs, ps.insert x (ps.getD y.var []))
    | .let x _ _ (.proj (.obj i) y) _ | .let x _ _ (.field i y) _ =>
      let (obs, next) := obs.extend (ps.getD y.var []) i
      (obs, ps.insert x next)
    | .let x _ _ (.vfield c i y) _ =>
      let (obs, next) := obs.extend (ps.getD y.var []) c
      let (obs, field) := obs.extend next i
      (obs, ps.insert x field)
    | .let _ _ _ (.ctor _ n ..) _ | .let _ _ _ (.reuse _ _ n ..) _ =>
      ({ obs with keys := obs.keys + 1, outputs := obs.outputs + n }, ps)
    | _ => catchall% (obs, ps)) (obs, ({} : HashMap Var (List Nat)))
  return result

structure Domain extends Observations where
  sizes : Array Nat
  adts : HashMap Ty.Key AdtInfo := {}
  deriving Inhabited

def Domain.of (ds : Array Decl) (adts : HashMap Ty.Key AdtInfo := {}) : Domain := Id.run do
  let obs := ds.foldl (Observations.add adts) {}
  let n := obs.edges.size
  let parents := obs.edges.fold (fun a (p, _) child => a.set! child p) (Array.replicate (n + 1) 0)
  let mut sizes := Array.replicate (n + 1) 1
  for i in [:n] do
    let child := n - i
    let count := sizes[child]!
    sizes := sizes.modify parents[child]! (· + count)
  return { toObservations := obs, sizes, adts }

def Domain.deps (dom : Domain) (ds : Deps) : Nat := 2 * dom.params + 1 - ds.length

def Domain.height (dom : Domain) : Nat := 3 * dom.deps [] + dom.keys + 3

mutual
def Val.restrictAt (dom : Domain) (p : Nat) : Val → Val
  | .mk true .. => .top
  | .mk false a s m l ks => .mk false a s m l (Val.restrictKids dom p ks)
def Val.restrictKids (dom : Domain) (p : Nat) : List (Nat × Val) → List (Nat × Val)
  | [] => []
  | (i, v) :: ks =>
    let rest := Val.restrictKids dom p ks
    match dom.edges[(p, i)]? with
    | none => rest
    | some child =>
      let w := Val.restrictAt dom child v
      if w.isEmpty then rest else (i, w) :: rest
end

def Val.restrict (dom : Domain) : Val → Val := Val.restrictAt dom 0

mutual
def Val.rankAt (dom : Domain) (p : Nat) : Val → Nat
  | .mk true .. => dom.height * dom.sizes[p]!
  | .mk false a s m l ks =>
    (a.map dom.deps).getD 0 + (s.map dom.deps).getD 0 +
    (m.map fun (keys, ds) => dom.keys - keys.length + dom.deps ds).getD 0 +
    (match l with | some .top => 2 | some _ => 1 | none => 0) + Val.rankKids dom p ks
def Val.rankKids (dom : Domain) (p : Nat) : List (Nat × Val) → Nat
  | [] => 0
  | (i, v) :: ks => Val.rankAt dom dom.edges[(p, i)]! v + Val.rankKids dom p ks
end

def Val.rank (dom : Domain) : Val → Nat := Val.rankAt dom 0

def Domain.rank (dom : Domain) (vs : List Val) : Nat := vs.foldl (fun n v => n + Val.rank dom v) 0

structure Ctx where
  bits : Nat
  sums : HashMap Lean.Name Val := {}
  fields : HashMap (Key × Nat) Val := {}
  pf : HashMap Lean.Name (List Val) := {}
  exts : HashMap Lean.Name ExtFn := {}

structure Input where
  bits : Nat
  sums : Lean.Name → Option Val
  fields : Key × Nat → Val
  pf : Lean.Name → List Val
  exts : HashMap Lean.Name ExtFn

def Ctx.input (cx : Ctx) : Input :=
  { bits := cx.bits, sums := (cx.sums[·]?), fields := (cx.fields.getD · Val.top), pf := (cx.pf.getD · []), exts := cx.exts }

structure St where
  env : HashMap Var Val := {}
  scans : HashMap Var Var := {}
  calls : HashMap Var (Lean.Name × List Val) := {}
  inputs : HashMap Cell (List Val) := {}
  rets : Array Val := #[]
  sites : HashMap Var (Key × List (Nat × Val)) := {}
  org : Lean.Name := .anonymous
  nats : HashMap Var Nat := {}
  keys : HashMap Var Ty.Lean := {}
  sumTags : HashMap Var (List Nat) := {}
  deriving Inhabited

abbrev M := StateM St

def St.sortedCalls (st : St) : Array (Var × Lean.Name × List Val) := st.calls.toArray.qsort (·.1 < ·.1)

def St.sortedSites (st : St) : Array (Var × Key × List (Nat × Val)) := st.sites.toArray.qsort (·.1 < ·.1)

def Input.get (cx : Input) : Cell → List Val
  | .pf f => cx.pf f
  | .sum g => [(cx.sums g).getD Val.top]
  | .field k => [cx.fields k]

def readCell (cx : Input) (k : Cell) : M (List Val) := do
  let vs := cx.get k
  modify fun s => { s with inputs := s.inputs.insert k vs }
  return vs

def val (x : Var) : M Val := return (← get).env.getD x {}
def setVal (x : Var) (v : Val) : M Unit := modify fun s => { s with env := s.env.insert x v }

def reads : List (Lean.Name × Nat × Option Nat) :=
  Prim.table (· matches .arr .arr .get! | .arr .arr .get | .arr .arr .uget | .arr .arr .getBor! | .arr .arr .getBor | .arr .arr .ugetBor)
    fun r => (r.arg? .arr).map (r.name, ·, r.arg? .dflt)

def made (k : Key) (fs : List (Nat × Val)) : Val :=
  (Val.ofFields fs).and (Val.leaf (made := some ([k], [])))

def expr0 (cx : Input) (x : Var) : Expr → M Unit
  | .var y => do setVal x (← val y)
  | .lit (.nat n) => if n ≤ Narrow.smallMaxOn cx.bits then setVal x (Val.leaf (sc := some [])) else pure ()
  | .conv c _ => do if c.kind ((← get).keys.getD x .anyTy) == .natBox then setVal x (Val.leaf (sc := some [])) else pure ()
  | .op (.excl o) ys => do
    let at_ (i : Nat) : M Val := match ys[i]? with | some y => val y | none => pure {}
    let write (a : Nat) (v? : Option Nat) : M Unit := do
      let av ← at_ a
      let vd : Option Deps ← match v? with | some i => do pure (← at_ i).scalar | none => pure (some [])
      match av.self, vd with
      | some d1, some d2 => setVal x (Val.leaf (arr := some (union d1 d2)))
      | _, _ => pure ()
    match o with
    | .uswap | .write .uswap => write 0 none
    | .write w@(.arr .arr _) => if let some (a, v?) := Narrow.colWrites.lookup w.name then write a v?
    | .ensure true => if let some d := (← at_ 0).self then setVal x (Val.leaf (arr := some d))
    | .test | .ensure false | .write (.arr .floats _) | .write (.arr .bytes _) | .take .. | .spare _ => pure ()
  | .prim f ys => do
    let at_ (i : Nat) : M Val := match ys[i]? with | some y => val y | none => pure {}
    if let some (a, d?) := reads.lookup f then
      let av ← at_ a
      let dd : Option Deps ← match d? with | some i => do pure (← at_ i).scalar | none => pure (some [])
      match av.self, dd with
      | some d1, some d2 => setVal x (Val.leaf (sc := some (union d1 d2)))
      | _, _ => pure ()
    else if let some (a, v?) := Narrow.colWrites.lookup f then
      let av ← at_ a
      let vd : Option Deps ← match v? with | some i => do pure (← at_ i).scalar | none => pure (some [])
      match av.self, vd with
      | some d1, some d2 => setVal x (Val.leaf (arr := some (union d1 d2)))
      | _, _ => pure ()
    else if Prim.emptyOf? f == some .arr then setVal x (Val.leaf (arr := some []))
    else if Prim.op? f == some (.arr .arr .replicate) then
      if let some d := (← at_ ((Prim.arg? f .val).getD 2)).scalar then setVal x (Val.leaf (arr := some d))
    else if Prim.numOp? .nat f matches some .sub | some .div | some .mod | some .shr then
      if let some d := (← at_ 0).scalar then setVal x (Val.leaf (sc := some d))
    else if f == `Array.append then
      match (← at_ 1).self, (← at_ 2).self with
      | some d1, some d2 => setVal x (Val.leaf (arr := some (union d1 d2)))
      | _, _ => pure ()
    else if ((Prim.sizeFn? f).bind fun _ => Prim.arg? f .arr).any (· < ys.length) then setVal x (Val.leaf (sc := some []))
  | .op (.cat o) ys => do
    let at_ (i : Nat) : M Val := match ys[i]? with | some y => val y | none => pure {}
    let leaf : CatLeaf → M (Option Deps)
      | .slice a _ _ _ => return (← at_ a).self
      | .get a _ d => do
        let av ← at_ a
        let dv ← at_ d
        return av.self.bind fun ad => dv.scalar.map (union ad)
      | .elem i => return (← at_ i).scalar
    let ds ← o.leaves.foldlM (fun acc l => do
      let d ← leaf l
      return acc.bind fun a => d.map (union a)) (some [])
    setVal x (Val.leaf (arr := ds))
  | .vmk c ys => do
    let tags := (← get).sumTags.getD x []
    unless tags.isEmpty do
      let payload := Val.ofFields (← ys.zipIdx.mapM fun (y, i) => return (i, ← val y))
      setVal x (Val.ofFields (tags.map fun t => (t, if t == c then payload else .top)))
  | .vfield c i y => do setVal x (((← val y).field c).field i)
  | .mk ys => do setVal x (Val.ofFields (← ys.zipIdx.mapM fun (y, i) => return (i, ← val y)))
  | .ctor c 0 0 0 [] => do setVal x (Val.leaf (sc := some []) (made := some ([((← get).org, c, 0, 0, 0)], [])))
  | .ctor c n u s fs => do site x ((← get).org, c, n, u, s) fs
  | .reuse _ c n u s _ fs => do site x ((← get).org, c, n, u, s) fs
  | .field i y => do setVal x ((← val y).field i)
  | .proj (.obj i) y => do
    let v ← val y
    let fv ← match v.madeAt [] with
      | some (none, _) => pure Val.top
      | some (some ks, d) => do
        let mut acc := Val.top
        for k in ks do
          if i < k.size then
            acc := acc.meet ((← readCell cx (.field (k, i))).headD .top)
        pure (acc.needing d)
      | none => pure {}
    setVal x ((v.field i).and fv)
  | .op (.arr (.small _) .obj) [a] => modify fun s => { s with scans := s.scans.insert x a }
  | .op (.arr .size _) _ => setVal x (Val.leaf (sc := some []))
  | .call g ys => do
    let vs ← ys.mapM (val ·.var)
    modify fun s => { s with calls := s.calls.insert x (g, vs.map Val.closed) }
    let r := (← readCell cx (.sum g)).headD .top
    setVal x (r.atCall vs)
  | _ => catchall% pure ()
where
  site (x : Var) (k : Key) (fs : List (Slot × Operand)) : M Unit := do
    let ofs ← fs.filterMapM fun (s, y) => match s with | .obj i => return some (i, ← val y) | _ => pure none
    modify fun st => { st with sites := st.sites.insert x (k, ofs.map fun (i, v) => (i, v.closed)) }
    setVal x (made k ofs)

def lenOp (op : AOp) (args : List Operand) : M (Option Len) := do
  let arg (i : Nat) : M (Option Len) := do match args[i]? with | some a => return (← val a).lenAt [] | none => return none
  match op with
  | .mkEmpty => return some (.k 0)
  | .replicate => let ns := (← get).nats; return (args[0]?.bind (ns[·.var]?)).map .k
  | .set! | .set | .uset | .swap | .swapIfInBounds | .reverse => arg 0
  | .push => return match ← arg 0 with | some (.k n) => some (.k (n + 1)) | some .top => some .top | _ => none
  | .pop => return match ← arg 0 with | some (.k n) => some (.k (n - 1)) | some .top => some .top | _ => none
  | .append => return match ← arg 0, ← arg 1 with
    | some (.k m), some (.k n) => some (.k (m + n))
    | some .top, some (.k _) | some (.k _), some .top | some .top, some .top => some .top
    | _, _ => none
  | _ => return none

def lenFact (cx : Input) (x : Var) : Expr → M Unit
  | .lit (.nat n) => modify fun s => { s with nats := s.nats.insert x n }
  | .prim f ys => do
    let l? ← match cx.exts[f]? with
      | some e => match e.aop? with
        | some op => lenOp op ((ys.zip e.params).filter (!·.2.erased) |>.map (·.1))
        | none => pure none
      | none => pure none
    if let some l := l? then setLen l
  | .op (.excl o) ys => do
    let l? ← match o with
      | .ensure true | .uswap | .write .uswap => match ys.head? with | some a => pure ((← val a).lenAt []) | none => pure none
      | .write w@(.arr .arr op) => if cx.exts.contains w.name then lenOp op ((ys.zip w.params).filter (!·.2.erased) |>.map (·.1)) else pure none
      | .test | .ensure false | .write (.arr .floats _) | .write (.arr .bytes _) | .take .. | .spare _ => pure none
    if let some l := l? then setLen l
  | .op (.arr op _) ys => do if let some l ← lenOp op ys then setLen l
  | _ => catchall% pure ()
where
  setLen (l : Len) : M Unit := do
    let v ← val x
    setVal x (v.setLen (some l))

def expr (cx : Input) (x : Var) (e : Expr) : M Unit := do expr0 cx x e; lenFact cx x e

def enter (x : Var) (a? : Option Var) (keep : Nat → Bool) (t : Bool) : M Unit := do
  setVal x ((← val x).ofTag keep)
  if let some a := a? then if t then setVal a ((← val a).setArr (some []))

def meetAll (start : List Val) (vss : List (List Val)) : List Val :=
  start.zipIdx.map fun pa => vss.foldl (fun acc vs => acc.meet (vs.getD pa.2 {})) pa.1

def code (dom : Domain) (cx : Input) (loops : HashSet JoinId) : Analysis (Analysis.T M (List (List Val))) Unit (List (List Val)) Unit where
  node _ _ fc := match fc with
    | .let x _ _ e (_, k) => do expr cx x e; k ()
    | .inc _ _ (_, k) | .dec _ (_, k) => k ()
    | .ret x => do
      let v ← val x
      modifyThe St fun s => { s with rets := s.rets.push v }
    | .unreachable | .jp .. | .jmp .. => pure ()
    | .cases x alts d => do
      let a? := (← getThe St).scans[x.var]?
      let save : M (List (Var × Val)) := (x.var :: a?.toList).mapM fun y => return (y, ← val y)
      let restore (saved : List (Var × Val)) : M Unit :=
        modify fun s => { s with env := saved.foldl (fun m (y, v) => m.insert y v) s.env }
      for pa1 in alts do
        let saved ← save
        enter x a? (· == pa1.1) (pa1.1 == 1)
        pa1.2.2 ()
        restore saved
      if let some (_, c) := d then
        let saved ← save
        enter x a? (fun c => !alts.any (·.1 == c)) (!alts.any (·.1 == 1))
        c ()
        restore saved
  jump _ _ ys js := do
    let vs ← ys.mapM (val ·.var)
    return (some (vs :: js.getD []), ())
  jp _ p k b := do
    let ((), js) ← k () none
    let entry := js.getD []
    let start : List Val := if entry.isEmpty then p.ps.map fun _ => {} else meetAll (p.ps.map fun _ => Val.top) entry
    let bind (vs : List Val) : M Unit := do
      for ((q, _), v) in p.ps.zip vs do setVal q v
    if !loops.contains p.j then
      bind start
      discard <| b () js
      return
    let s0 ← getThe St
    let t0 ← get
    let round (vs : List Val) := do
      set t0
      modifyThe St fun s => { s0 with inputs := s.inputs }
      bind vs
      let (_, js') ← b () js
      return (meetAll vs (js'.getD [])).map (Val.restrict dom)
    discard <| Fix.shrinkM dom.rank round (start.map (Val.restrict dom))

def walkDecl (dom : Domain) (cx : Input) (d : Decl) (loops : HashSet JoinId) : St :=
  let walk : M Unit := do
    let pf ← readCell cx (.pf d.name)
    for ((x, t), i) in d.params.zipIdx do
      match t.lay with
      | .obj => setVal x ((param i).and (pf.getD i {}))
      | .struct .. | .sum _ => setVal x (pf.getD i {})
      | _ => catchall% pure ()
    (code dom cx loops).eval () d.body
  let sumTags := d.foldBinders (fun m x t =>
    match t.lay with
    | .sum n => match dom.adts[n]? with
      | some a => m.insert x (List.range a.vals.length)
      | none => m
    | _ => catchall% m) {}
  walk.run { org := (d.made.getLast?.map (·.1)).getD d.name, keys := d.keyMap, sumTags } |>.2

def decl (cx : Ctx) (d : Decl) (loops : HashSet JoinId := d.body.recursiveJps) : St :=
  walkDecl (Domain.of #[d]) cx.input d loops

def lets (c : Code) : HashSet Var :=
  Code.para (fun _ fc => match fc with
  | .let x t _ e s => if t.lay == .obj && !((e matches .lit _ | .ctor _ 0 0 0 []) || e.conv?.any fun (cv, _) => cv.kind t.key == .natBox) then s.insert x else s
  | .inc _ _ s | .dec _ s => s
  | .jp _ ps _ b k => ps.foldl (fun s pa => if pa.2.lay == .obj then s.insert pa.1 else s) (b.union k)
  | .cases _ alts d => alts.foldl (fun s pa => s.union pa.2) (d.getD {})
  | .jmp .. | .ret _ | .unreachable => {}) c

def refs (c : Code) : List Lean.Name × List Lean.Name := Code.para (fun _ fc => match fc with
  | .let _ _ _ e (c, o) =>
    match e with
    | .call g _ => (g :: c, o)
    | .pap g .. | .prim g _ => (c, g :: o)
    | .lit (.static v) => (c, v.clos.map (·.1) ++ o)
    | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.nat _) | .lit .erased | .lit (.str _) | .lit (.boxed ..) | .var _ | .ctor .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => (c, o)
  | .inc _ _ r | .dec _ r => r
  | .jp _ _ _ (c1, o1) (c2, o2) => (c1 ++ c2, o1 ++ o2)
  | .cases _ alts d => (alts.map (·.2) ++ d.toList).foldl (fun pa pa1 => (pa.1 ++ pa1.1, pa.2 ++ pa1.2)) ([], [])
  | .jmp .. | .ret _ | .unreachable => ([], [])) c

def sameMap [BEq α] [Hashable α] [BEq β] (a b : HashMap α β) : Bool := a.size == b.size && a.toList.all fun (k, v) => b[k]? == some v

def cells (c : Code) : HashSet Var := Code.para (fun _ fc => match fc with
  | .let x t _ _ s => if t.lay matches .obj | .adt .. then s.insert x else s
  | .inc _ _ s | .dec _ s => s
  | .jp _ ps _ b k => ps.foldl (fun s pa => if pa.2.lay matches .obj | .adt .. then s.insert pa.1 else s) (b.union k)
  | .cases _ alts d => alts.foldl (fun s pa => s.union pa.2) (d.getD {})
  | .jmp .. | .ret _ | .unreachable => {}) c

def oneTag (v : Var → Option Val) (xs : HashSet Var) (c : Code) : List (Var × Nat) := c.collect fun
  | .cases x .. => if !xs.contains x.var then [] else match (v x.var).bind (·.madeAt []) with
    | some (some (k :: ks), []) => if ks.all (·.cidx == k.cidx) then [(x.var, k.cidx)] else []
    | _ => []
  | _ => []

def fold (ts : List (Var × Nat)) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite {
    cases := fun _ x alts d =>
      match ts.lookup x.var with
      | some t => match alts.lookup t, d with
        | some b, _ | none, some b => .cases x [(t, b)] none
        | none, none => .cases x alts d
      | none => .cases x alts d }) () c

def showKey (k : Key) : String := s!"{k.1}:{k.2.1}.{k.2.2.1}.{k.2.2.2.1}.{k.2.2.2.2}"

structure Scope where
  ds : List Decl
  root : Decl → Bool
  rs : HashMap Lean.Name (List Lean.Name × List Lean.Name)

def scope (p : Program) (opn : Lean.Name → Bool) : Scope :=
  let rs : HashMap Lean.Name (List Lean.Name × List Lean.Name) := p.decls.foldl (init := {}) fun m d => m.insert d.name (refs d.body)
  let named : HashSet Lean.Name := rs.fold (init := {}) fun s _ (_, o) => o.foldl (·.insert ·) s
  let cbs := p.callbacks.map (·.fn)
  let root (d : Decl) : Bool :=
    opn d.name || named.contains d.name || d.flatOf?.isSome || cbs.contains d.name || (d.madeAs .hpl).any cbs.contains
  let live := Graph.reach (rs.fold (fun g n (c, _) => g.insert n c) {}) ((p.decls.filter root).map (·.name))
  { ds := p.decls.filter (live.contains ·.name), root, rs }

structure Problem where
  nodes : Array Decl
  initial : Ctx
  domain : Domain

def problem (bits : Nat) (p : Program) (opn : Lean.Name → Bool) : Problem := Id.run do
  let { ds, root, rs } := scope p opn
  let called : HashSet Lean.Name := ds.foldl (fun s d => (rs.getD d.name ([], [])).1.foldl (·.insert ·) s) {}
  let cx : Ctx := { bits, pf := ds.foldl (init := {}) fun m d =>
                          if !root d then m.insert d.name (d.params.map fun _ => if called.contains d.name then Val.top else {}) else m,
                        exts := p.extMap }
  let nodes := ds.toArray.qsort (·.name.cmp ·.name == .lt)
  return { nodes, initial := cx, domain := Domain.of nodes p.adtMap }

def meetArgs (a b : List Val) : List Val := a.zipIdx.map fun (v, i) => v.meet (b.getD i {})

private def logDrop (drops : Array String) (caller g : Lean.Name) (q vs : List Val) : Array String :=
  let lost := (List.range q.length).filter fun i => (q.getD i {}).self == some [] && (vs.getD i {}).self != some []
  if lost.isEmpty then drops else drops.push s!"elems\t{g}\tdropped\t{lost}\tby {caller}"

structure Solution where
  cx : Ctx
  states : HashMap Lean.Name St := {}
  drops : Array String := #[]

private structure Saved where
  domain : Domain
  d : Decl
  bits : Nat
  exts : HashMap Lean.Name ExtFn
  st : St

private abbrev Memo := HashMap Lean.Name (List Saved)

private def St.matchesInput (st : St) (cx : Input) : Bool :=
  st.inputs.all fun k vs => cx.get k == vs

private def Saved.matchesInput (s : Saved) (dom : Domain) (d : Decl) (cx : Input) : Bool :=
  Unbox.samePtr s.d d && Unbox.samePtr s.domain dom && s.bits == cx.bits && Unbox.samePtr s.exts cx.exts && s.st.matchesInput cx

private def Ctx.rank (cx : Ctx) (dom : Domain) : Nat :=
  let missing := dom.outputs - (cx.sums.size + cx.fields.size)
  let n := cx.pf.fold (fun n _ vs => n + dom.rank vs) (missing * Val.rank dom .top)
  let n := cx.sums.fold (fun n _ v => n + Val.rank dom v) n
  cx.fields.fold (fun n _ v => n + Val.rank dom v) n

private structure Iteration extends Solution where
  memo : Memo := {}

private def Ctx.put (cx : Ctx) (k : Cell) (vs : List Val) : Ctx :=
  match k with
  | .pf g => { cx with pf := cx.pf.insert g vs }
  | .sum f => { cx with sums := cx.sums.insert f (vs.headD {}) }
  | .field k => { cx with fields := cx.fields.insert k (vs.headD {}) }

private def Problem.step (prob : Problem) (prior : Option Memo) (s : Iteration) : Iteration := Id.run do
  let input := s.cx.input
  let dom := prob.domain
  let mut states := s.states
  let mut memo := s.memo
  let mut drops := s.drops
  let mut rows : HashMap Cell (List Val) := {}
  let add (rows : HashMap Cell (List Val)) (k : Cell) (vs : List Val) :=
    rows.insert k (meetArgs (rows.getD k (input.get k)) vs)
  for d in prob.nodes do
    if states[d.name]?.any (·.matchesInput input) then continue
    let cached := prior.bind fun m => (m.getD d.name []).find? (·.matchesInput dom d input)
    let st := match cached with
      | some r => r.st
      | none => walkDecl dom input d d.body.recursiveJps
    if prior.isSome then
      let entry : Saved := { domain := dom, d, bits := input.bits, exts := input.exts, st }
      memo := memo.insert d.name (entry :: memo.getD d.name [])
    states := states.insert d.name st
    for v in st.rets do rows := add rows (.sum d.name) [v]
    for (_, (g, vs)) in st.sortedCalls do
      if let some q := s.cx.pf[g]? then
        drops := logDrop drops d.name g q vs
        rows := add rows (.pf g) vs
    for (_, (k, ofs)) in st.sortedSites do
      for j in [:k.size] do rows := add rows (.field (k, j)) [(ofs.lookup j).getD {}]
  let mut cx := s.cx
  for (k, vs) in rows do
    let old := input.get k
    let vs := vs.map (Val.restrict dom)
    if old != vs then cx := cx.put k vs
  return { cx, states, drops, memo }

private def Problem.run (prob : Problem) (prior : Option Memo) : Solution × Memo :=
  let r := Fix.shrink (·.cx.rank prob.domain) (prob.step prior) { cx := prob.initial }
  (r.toSolution, r.memo)

def solve (bits : Nat) (p : Program) (opn : Lean.Name → Bool) : Solution :=
  ((problem bits p opn).run none).1

abbrev Sel := HashMap Lean.Name (List Var × List Var × List (Var × Nat))

def isArray (v : Val) : Bool := v.self == some [] && !v.hasTops

def select (ds : Array Decl) (r : Solution) : Sel × Array String := Id.run do
  let cx := r.cx
  let mut log := r.drops
  let mut sel : Sel := {}
  for d in ds do
    let st := r.states[d.name]!
    let xs := st.env.fold (init := []) fun acc x v => if isArray v then x :: acc else acc
    let objs := lets d.body
    let ss := st.env.fold (init := []) fun acc x v => if v.scalar == some [] && !v.hasTops && objs.contains x then x :: acc else acc
    let q := ((cx.pf.getD d.name []).zipIdx.filter (isArray ·.1)).map (·.2)
    unless q.isEmpty do log := log.push s!"elems\t{d.name}\tparams\t{q}"
    unless xs.isEmpty do log := log.push s!"elems\t{d.name}\tarrays\t{xs.length}"
    unless ss.isEmpty do log := log.push s!"elems\t{d.name}\tscalars\t{ss.length}"
    let ts := oneTag (st.env[·]?) (cells d.body |>.insertMany (d.params.filterMap fun (x, t) => if t.lay matches .obj | .adt .. then some x else none)) d.body
    for (x, c) in ts do log := log.push s!"elems\t{d.name}\tcases\tx_{x}\tone-constructor\t{c}"
    sel := sel.insert d.name (xs.mergeSort, ss.mergeSort, ts)
  for ((k, i), v) in cx.fields.toList.mergeSort (fun a b => showKey a.1.1 ++ s!"#{a.1.2}" ≤ showKey b.1.1 ++ s!"#{b.1.2}") do
    let ws := (if isArray v then ["elements-small"] else []) ++ (if v.scalar == some [] && !v.hasTops then ["scalar"] else []) ++
      (match v.madeAt [] with | some (some ks, []) => if !v.hasTops then [s!"made={"|".intercalate (ks.map showKey)}"] else [] | _ => [])
    unless ws.isEmpty do log := log.push s!"elems\tprogram\tfield\t{showKey k}#{i}\t{" ".intercalate ws}"
  return (sel, log)

def analyse (bits : Nat) (p : Program) (opn : Lean.Name → Bool) : Sel × Array String :=
  let prob := problem bits p opn
  select prob.nodes (prob.run none).1

def loopSites (d : Decl) : List Var :=
  if d.body.callsTo d.name then d.body.collect fun
    | .let _ _ _ (.op (.excl (.ensure true)) [a]) _ => [a.var]
    | .dec x _ => [x]
    | _ => catchall% []
  else []

private def score (sites : Array (Lean.Name × List Var)) (r : Solution) : Nat :=
  sites.foldl (fun n (f, xs) => n + xs.countP fun x => r.states[f]!.env[x]?.any isArray) 0

def scans (c : Code) : List Var := c.collect fun
  | .let x _ _ (.op (.arr (.small _) .obj) _) _ => [x]
  | _ => []

def dropScan (x : Var) (c : Code) : Code := Code.rewriteLets (fun y e => if y == x && e matches .op (.arr (.small _) .obj) _ then some (.lit (.bool true)) else none) c

def markElems (a s : List Var) (d : Decl) : Decl :=
  if a.isEmpty && s.isEmpty && !d.binders.any (fun (_, t) => t.facts.selem || t.facts.sscalar) then d else
  let a := Std.HashSet.ofList a
  let s := Std.HashSet.ofList s
  d.mapTL fun x t => { t with facts := { t.facts with selem := a.contains x, sscalar := s.contains x } }

def program (bits : Nat) (p : Program) (opn : Lean.Name → Bool) : Program × Array String := Id.run do
  let mut prob := problem bits p opn
  let candidates := p.decls.filterMap fun d => match scans d.body with
    | [] => none
    | xs => some (d, xs)
  let mut (result, memo) := prob.run (if candidates.isEmpty then none else some {})
  let sites := if candidates.isEmpty then #[] else prob.nodes.map fun d => (d.name, loopSites d)
  let mut best := score sites result
  let mut log := #[]
  let live := prob.nodes.foldl (init := ({} : HashMap Lean.Name Nat)) (fun m d => m.insert d.name m.size)
  let mut done : HashMap Lean.Name Decl := {}
  for (d, xs) in candidates.toArray.qsort (·.1.name.cmp ·.1.name == .lt) do
    let mut current := d
    for x in xs do
      let candidate := { current with body := dropScan x current.body }
      if let some i := live[d.name]? then
        let q := { prob with nodes := prob.nodes.set! i candidate }
        let (trial, next) := q.run (some memo)
        let n := score sites trial
        if n < best then
          log := log.push s!"elems\t{d.name}\tscan\tx_{x}\tkept\t{best - n} sites in loops need its fact"
          continue
        prob := q
        result := trial
        memo := next
        best := n
      current := candidate
      log := log.push s!"elems\t{d.name}\tscan\tx_{x}\tdropped\tno loop's copy or release needs its fact"
    done := done.insert d.name current
  let (sel, log') := select prob.nodes result
  let q := p.mapDecls fun d =>
    let d := done.getD d.name d
    let (a, s, ts) := sel.getD d.name ([], [], [])
    markElems a s (if ts.isEmpty then d else { d with body := fold ts d.body })
  return (q, log' ++ log)

def fixTy (adts : HashMap Ty.Key AdtInfo) (v : Val) : Ty → Ty
  | .arr e => match v.lenAt [] with
    | some (.k k) => if Ty.fixedOk adts k e then Ty.fixed k e else .arr e
    | _ => .arr e
  | t@(.struct n r) =>
    if t.fixed?.isSome then t else
    .struct n { r with fields := r.fields.map fun pa => match pa.1 with | .obj j => (pa.1, fixTy adts (v.field j) pa.2) | _ => (pa.1, pa.2) }
  | t => t

def fixHints (bits : Nat) (p : Program) (opn : Lean.Name → Bool) (keep : Lean.Name → Bool := fun _ => false) : Program × Array String := Id.run do
  let adts : HashMap Ty.Key AdtInfo := p.adtMap
  let r := solve bits p opn
  let cx := r.cx
  let mut log : Array String := #[]
  let mut out : Array Decl := #[]
  for d in p.decls do
    let some st := r.states[d.name]? | out := out.push d; continue
    let wants := d.wants
    if wants.isEmpty && d.ret.want.isNone then out := out.push d; continue
    let sig := keep d.name
    let fix (x : Var) (t : Ty) : Ty := if sig && d.params.any (·.1 == x) then t else fixTy adts (st.env.getD x {}) t
    let ret := d.ret.keepHint (!·.tupOnly)
    let ret := if sig then ret else ret.annotate (ret.annotation.map (fixTy adts ((cx.sums[d.name]?).getD {})))
    let uret := ret.hint
    for (x, t) in wants.toList do
      let t' := fix x t
      if t != t' then log := log.push s!"elems\t{d.name}\tfixed\tx_{x}\t{t'.show}"
    if uret != d.ret.want then log := log.push s!"elems\t{d.name}\tfixed\tret\t{(uret.map (·.show)).getD ""}"
    out := out.push { d.mapTL (fun x t => if t.want.isNone then t else t.annotate (t.annotation.map (fix x))) with ret }
  return (p.withDecls out.toList, log)

structure In where
  linked : Pipeline.Linked

end Hpl.Elems

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure FixedP where
  index : PassCache.Facts.Index
  word : Nat
  gates : Gates
  outside : Outside
  abiDefs : NameSet

def fixed : Pass Unit Unit phN phN :=
  let ks : List Knob := [.fixed]
  { name := "fixed"
    Params := FixedP
    params c _ := { index := c.facts.index, word := c.flags.word, gates := gates ks c, outside := c.outside, abiDefs := abiDefsOf c.pre }
    enabled c := c.unbox && !c.flags.off .fixed
    run := fun prm _ counted => do
      let ix := prm.index
      let fxOut := recordsOf prm.outside counted
      return (.out (← logged (Elems.fixHints prm.word counted (fun n => ix.locals.contains n || prm.abiDefs.contains n || fxOut.contains n) fxOut.contains)), ()) }

structure ElemsP where
  index : PassCache.Facts.Index
  word : Nat
  gates : Gates
  outside : Outside
  abiDefs : NameSet

def elems : Pass Elems.In Entered phC phC :=
  let ks : List Knob := [.elems]
  withFrozenJpContracts {
    name := "elems"
    Params := ElemsP
    params c _ := { index := c.facts.index, word := c.flags.word, gates := gates ks c, outside := c.outside, abiDefs := abiDefsOf c.pre }
    run := fun prm i prog => do
      let en : Entered := { outward := recordsOf prm.outside prog }
      let opn := opnOf i.linked prm.outside en prm.abiDefs
      let q ← if prm.gates.off .elems then logged (prog, #[]) else logged (Elems.program prm.word prog opn)
      return (.out q, en) }

end Hpl.Pipeline.Passes
