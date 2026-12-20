module

public import Hpl.Front.IRUtil
public import Hpl.Front.Again
public import Hpl.Pass.RCDefs

public section

namespace Hpl.Reuse

open Std

@[expose] def incN (c : Code) : Nat := Code.para (fun _ fc => match fc with
  | .let _ _ _ _ k | .dec _ k => k
  | .inc _ _ k => k + 1
  | .jp _ _ _ b k => b + k
  | .cases _ alts d => (alts.map (·.2)).sum + (match d with | some a => a | none => 0)
  | .jmp .. | .ret _ | .unreachable => 0) c

section
set_option linter.unusedSimpArgs false

theorem incN_let : incN (.let x t ct e k) = incN k := by delta incN; rw [Code.para_eq] <;> rfl
theorem incN_dec : incN (.dec x k) = incN k := by delta incN; rw [Code.para_eq] <;> rfl
theorem incN_inc : incN (.inc x n k) = incN k + 1 := by delta incN; rw [Code.para_eq] <;> rfl
theorem incN_jp : incN (.jp j ps jc b k) = incN b + incN k := by delta incN; rw [Code.para_eq] <;> rfl
theorem incN_cases : incN (.cases x alts d) = (alts.map fun p => incN p.2).sum + (match d with | some a => incN a | none => 0) := by
  delta incN; rw [Code.para_eq]; cases d <;> simp only [Code.out, Code.F.map, List.map_map, Function.comp_def, Option.map]
theorem incN_jmp : incN (.jmp j xs) = 0 := by delta incN; rw [Code.para_eq] <;> rfl
theorem incN_ret : incN (.ret x) = 0 := by delta incN; rw [Code.para_eq] <;> rfl
theorem incN_unreachable : incN .unreachable = 0 := by delta incN; rw [Code.para_eq] <;> rfl

end

attribute [irreducible, hpl_eqns incN_let incN_dec incN_inc incN_jp incN_cases incN_jmp incN_ret incN_unreachable] incN

theorem _root_.Hpl.le_sum_map {f : α → Nat} : ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | _ :: l, a, .head _ => by simp
  | b :: l, a, .tail _ h => by have := le_sum_map (f := f) h; simp; omega

theorem incN_alt {p : Nat × Code} {alts : List (Nat × Code)} (h : p ∈ alts) (x : Operand) (d : Option Code) :
    incN p.2 ≤ incN (.cases x alts d) := by
  have := le_sum_map (f := fun p : Nat × Code => incN p.2) h
  cases d <;> simp only [incN] <;> omega

theorem incN_dflt {a : Code} {d : Option Code} (h : d = some a) (x : Operand) (alts : List (Nat × Code)) :
    incN a ≤ incN (.cases x alts d) := by
  subst h; simp only [incN]; omega

structure Ctx where
  owned : Expr → List Var
  observed : Bool := true
  jps : HashMap JoinId Bool := {}
  bodies : HashMap JoinId (List (Var × Place.TL) × Code) := {}
  anc : List (Var × HashMap JoinId Bool) := []
  mks : HashMap Var (List Operand) := {}

abbrev M := StateM Var

def jfUnion (a b : List JoinId) : List JoinId := b.foldl (fun a x => if a.contains x then a else a ++ [x]) a

def jfJoin (j : JoinId) (fb fk : List JoinId) : List JoinId :=
  jfUnion (fk.filter (· != j)) (if fk.contains j then fb.filter (· != j) else [])

def jfReach (fb : HashMap JoinId Bool) (fj : List JoinId) : Bool := fj.any fun j => fb.getD j false

def S (mks : HashMap Var (List Operand)) (w : Var) (sh : Shape) (old : Nat) (fb : HashMap JoinId Bool) (c : Code) :
    Code × Bool × List JoinId :=
  Code.walkP (fun fb c fc => match fc with
    | .let y t ct e (k0, k) =>
      let (k, ch, fj) := k fb
      match allocOf mks e with
      | some (.ctor cidx s u ss fs) =>
        if (s, u, ss) == sh && !jfReach fb fj then (.let y t ct (.reuse (.of w) cidx s u ss (cidx != old) fs) k0, true, fj)
        else (.let y t ct e k, ch, fj)
      | _ => (.let y t ct e k, ch, fj)
    | .jp j ps jc (_, b) (_, k) =>
      let (b, chb, fjb) := b (fb.insert j true)
      let (k, chk, fjk) := k (fb.insert j (chb || jfReach fb fjb))
      (.jp j ps jc b k, chb || chk, jfJoin j fjb fjk)
    | .cases y alts d =>
      let alts := alts.map fun p => let (a, ch, fj) := p.2.2 fb; ((p.1, a), ch, fj)
      let d := d.map (·.2 fb)
      (.cases y (alts.map (·.1)) (d.map (·.1)), alts.any (·.2.1) || d.any (·.2.1),
        alts.foldl (fun f p => jfUnion f p.2.2) (d.elim [] (·.2.2)))
    | .inc y n (_, k) => let (k, ch, fj) := k fb; (.inc y n k, ch, fj)
    | .dec y (_, k) => let (k, ch, fj) := k fb; (.dec y k, ch, fj)
    | .jmp j _ => (c, false, [j])
    | .ret .. | .unreachable => (c, false, [])) fb c

def copy (ren : HashMap Var Var) (c : Code) : M Code := Code.walk (fun ren c fc => match fc with
  | .let y t ct e k => do
    let y' ← fresh
    return .let y' t ct (Version.renameExpr ren e) (← k (ren.insert y y'))
  | .ret y => return .ret (y.map fun v => ren.getD v v)
  | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => return c) ren c

attribute [irreducible] copy

def expand (bodies : HashMap JoinId (List (Var × Place.TL) × Code)) (sh : Shape) (c : Code) : M Code :=
  Code.walk (fun bodies c fc => match fc with
    | .let y t ct e k => do
      if (match e with | .ctor _ s u ss _ => (s, u, ss) == sh | _ => false) then return c
      return .let y t ct e (← k bodies)
    | .jp j ps jc b k => return .jp j ps jc (← b bodies) (← k (bodies.erase j))
    | .cases y alts d => return .cases y (← alts.mapM fun p => return (p.1, ← p.2 bodies)) (← d.mapM (· bodies))
    | .inc y n k => return .inc y n (← k bodies)
    | .dec y k => return .dec y (← k bodies)
    | .jmp j ys =>
      match bodies[j]? with
      | some (ps, b) => if copyable sh 8 false b then copy (HashMap.ofList ((ps.map (·.1)).zip (ys.map (·.var)))) b else return c
      | none => return c
    | .ret .. | .unreachable => return c) bodies c

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] expand

def place (mks : HashMap Var (List Operand)) (bodies : HashMap JoinId (List (Var × Place.TL) × Code)) (x : Var) (sh : Shape) (old : Nat) (c : Code) : M Code := do
  let w ← fresh
  let (c', ch, _) := S mks w sh old {} (← expand bodies sh c)
  return if ch then .let w .internal false (.reset sh.1 (.of x) []) c' else c

inductive LT where
  | mk (live : Bool) (kids : List LT)
  deriving Inhabited

def LT.live : LT → Bool
  | .mk l _ => l

def LT.kid : LT → Nat → LT
  | .mk _ ks, i => ks.getD i (.mk false [])

def ancTree (anc : List (Var × HashMap JoinId Bool)) (c : Code) : LT :=
  if anc.isEmpty then .mk false [] else
  let P : HashSet Var := anc.foldl (fun s (p, _) => s.insert p) {}
  let M : HashMap JoinId Bool := anc.foldl (fun m (_, mp) => mp.fold (fun m j b => if b then m.insert j true else m) m) {}
  Code.walk (ρ := HashMap JoinId Bool) (γ := LT) (fun env _ fc => match fc with
    | .let _ _ _ e k =>
      let t := k env
      .mk ((Expr.vars e).any P.contains || t.live) [t]
    | .cases y alts d =>
      let rs := alts.map (·.2 env) ++ d.toList.map (· env)
      .mk (P.contains y.var || rs.any (·.live)) rs
    | .jp j _ _ b k =>
      let tb := b env
      let tk := k (env.insert j tb.live)
      .mk tk.live [tb, tk]
    | .jmp j ys => .mk (ys.any (fun y => P.contains y.var) || env.getD j false) []
    | .ret y => .mk (P.contains y.var) []
    | .unreachable => .mk false []
    | .inc y _ k | .dec y k =>
      let t := k env
      .mk (P.contains y || t.live) [t]) M c

def placeDead (cx : Ctx) (x : Var) (sh : Shape) (old : Nat) (c : Code) : M Code :=
  if !cx.observed then pure c else Code.walk (ρ := LT) (fun t c fc =>
  if !t.live then place cx.mks cx.bodies x sh old c else
  match fc with
  | .let y ty ct e k => return .let y ty ct e (← k (t.kid 0))
  | .cases y alts d => return .cases y (← alts.zipIdx.mapM fun (p, i) => return (p.1, ← p.2 (t.kid i))) (← d.mapM (· (t.kid alts.length)))
  | .jp .. | .jmp .. | .ret _ | .unreachable | .inc .. | .dec .. => return c) (ancTree cx.anc c) c

def Dgo (cx : Ctx) (x : Var) (sh : Shape) (old : Nat) (c : Code) : M (Code × Bool) := Code.walkP (ρ := Ctx) (fun cx c fc =>
  let D (go : Ctx → M (Code × Bool)) : M Code := do
    let (c, alive) ← go cx
    if alive then return c else placeDead cx x sh old c
  match fc with
  | .cases y alts d => do
    if liveIn x cx.jps c then
      let alts ← alts.mapM fun p => return (p.1, ← D p.2.2)
      return (.cases y alts (← d.mapM (D ·.2)), true)
    else return (c, false)
  | .jp j ps jc (_, b) (_, k) => do
    let (b, _) ← b { cx with jps := cx.jps.insert j true, anc := cx.anc.map fun (p, m) => (p, m.insert j true) }
    let (k, found) ← k { cx with jps := cx.jps.insert j (liveIn x cx.jps b), anc := cx.anc.map fun (p, m) => (p, m.insert j (liveIn p m b)), bodies := cx.bodies.insert j (ps, b) }
    return (.jp j ps jc b k, found)
  | .let y t ct e (k0, k) => do
    if (match e with | .ctor _ _ _ _ fs => fs.any (·.2.var == x) | _ => false) then return (.let y t ct e k0, true)
    let cx := match e with
      | .proj _ p => if !ct && p.cast.isNone && p.var == x then { cx with observed := true } else cx
      | _ => catchall% cx
    let (k, found) ← k cx
    if found then return (.let y t ct e k, true)
    if (cx.owned e).contains x then return (.let y t ct e k, true)
    if (Expr.vars e).contains x then return (.let y t ct e (← placeDead cx x sh old k), true)
    return (.let y t ct e k, false)
  | .jmp .. | .ret _ | .unreachable | .inc .. | .dec .. => return (c, liveIn x cx.jps c)) cx c

def D (cx : Ctx) (x : Var) (sh : Shape) (old : Nat) (c : Code) : M Code := do
  let (c, alive) ← Dgo cx x sh old c
  if alive then return c else placeDead cx x sh old c

structure Records where
  boxed : HashMap Ty.Lean (Nat × Shape)
  heap : HashMap Ty.Key (Nat × Shape)

private def record? (r : Rec) (hdr : Hdr) : Option (Nat × Shape) := do
  let .ctor tag := r.lean | none
  let ⟨o, u, s⟩ := hdr
  guard ((o, u, s) != (0, 0, 0))
  return (tag, o, u, s)

def recordsOf (p : Program) : Records :=
  let boxed := p.types.foldl (fun (m : HashMap Ty.Lean (Nat × Shape)) row => Id.run do
    let some (.struct (.lean key) r) := row.rep.join | return m
    unless row.key == key && key.explicit && !key.hasVar && !key.anyHead do return m
    let some entry := record? r r.leanHdr | return m
    return m.insert key entry) {}
  let heap := p.adtMap.fold (fun (m : HashMap Ty.Key (Nat × Shape)) key a => Id.run do
    if a.byValue then return m
    let [r] := a.ctors | return m
    let some entry := record? r r.place.1 | return m
    return m.insert key entry) {}
  { boxed, heap }

private structure Candidates where
  projections : HashSet Var := {}
  matched : HashSet Var := {}
  shapes : HashSet Shape := {}

private def candidates (mks : HashMap Var (List Operand)) (body : Code) : Candidates :=
  body.fold (fun cs c => match c with
    | .let _ _ false (.proj _ { var := x, cast := none, .. }) _ => { cs with projections := cs.projections.insert x }
    | .let _ _ _ e _ =>
      match allocOf mks e with
      | some (.ctor _ o u s _) => { cs with shapes := cs.shapes.insert (o, u, s) }
      | _ => cs
    | .cases x .. => { cs with matched := cs.matched.insert x.var }
    | _ => catchall% cs) {}

def R (owned : Expr → List Var) (ownedVar : Var → Bool) (shape : Var → Nat → Option Shape) (anc : Var → List Var)
    (mks : HashMap Var (List Operand)) (records : Records) (params : List (Var × Place.TL)) (c : Code) : M Code :=
  let cs := candidates mks c
  let donor (x : Var) (t : Place.TL) : Option (Nat × Shape) := do
    guard (cs.projections.contains x && !cs.matched.contains x && ownedVar x)
    let (tag, sh) ← match t.lay with
      | .adt n => records.heap[n]?
      | .obj => records.boxed[t.key]?
      | _ => catchall% none
    guard (cs.shapes.contains sh)
    return (tag, sh)
  let context (jps : List (JoinId × List (Var × Place.TL) × Code)) (x : Var) : Ctx :=
    let liveOf (x : Var) : HashMap JoinId Bool := jps.foldl (fun m (j, _, b) => m.insert j (liveIn x m b)) {}
    { owned, jps := liveOf x, anc := (anc x).map fun p => (p, liveOf p)
      bodies := HashMap.ofList jps, mks }
  let bind jps (ps : List (Var × Place.TL)) (body : Code) : M Code :=
    ps.foldrM (fun (x, t) k => match donor x t with
      | some (tag, sh) => D { context jps x with observed := false } x sh tag k
      | none => pure k) body
  let walk := Code.walk (fun (done, jps) _ fc =>
    match fc with
    | .let y t ct e k => do
      if !ct && t.lay == .obj && (e matches .proj (.obj _) { cast := none, .. }) && ownedVar y then
        if let some (tag, sh) := records.boxed[t.key]? then
          let body ← k (done.insert y, jps)
          return .let y t ct e (← D (context jps y) y sh tag body)
      let body ← k (done, jps)
      unless ct do
        if let some (tag, sh) := donor y t then
          return .let y t ct e (← D { context jps y with observed := false } y sh tag body)
      return .let y t ct e body
    | .jp j ps jc b k => do
      let b ← bind jps ps (← b (done, jps))
      return .jp j ps jc b (← k (done, jps ++ [(j, ps, b)]))
    | .cases x alts d => do
      let try_ := ownedVar x.var && !done.contains x.var
      let done' := done.insert x.var
      let cx : Thunk Ctx := ⟨fun _ => context jps x.var⟩
      let alts ← alts.mapM fun p => do
        let a ← p.2 (done', jps)
        match (if try_ then shape x.var p.1 else none) with
        | some sh => return (p.1, ← D cx.get x.var sh p.1 a)
        | none => return (p.1, a)
      return .cases x alts (← d.mapM (· (done', jps)))
    | .inc y n k => return .inc y n (← k (done, jps))
    | .dec y k => return .dec y (← k (done, jps))
    | .jmp j xs => return .jmp j xs
    | .ret x => return .ret x
    | .unreachable => return .unreachable) (({} : HashSet Var), []) c
  walk >>= bind [] params

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] R

def parents (m : HashMap Var Var) (c : Code) : HashMap Var Var := c.fold (fun m c => match c with
  | .let y _ _ (.proj (.obj _) p) _ => m.insert y p.var
  | _ => m) m

def dropMks (c : Code) : Code := Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .let v t ct e k => match e with
    | .mk _ => let k := k (); if liveIn v {} k then .let v t ct e k else k
    | _ => .let v t ct e (k ())
  | .jp j ps jc b k => .jp j ps jc (b ()) (k ())
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2 ())) (d.map (· ()))
  | .inc y n k => .inc y n (k ())
  | .dec y k => .dec y (k ())
  | .jmp .. | .ret _ | .unreachable => c) () c

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] dropMks

def pruneF (c : Code) : Code × List JoinId := Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .let y t ct e k => let (k, fj) := k (); (.let y t ct e k, fj)
  | .jp j ps jc b k =>
    let (k, fk) := k ()
    if fk.contains j then let (b, fb) := b (); (.jp j ps jc b k, jfJoin j fb fk) else (k, fk)
  | .cases x alts d =>
    let alts := alts.map fun p => let (a, fj) := p.2 (); ((p.1, a), fj)
    let d := d.map (· ())
    (.cases x (alts.map (·.1)) (d.map (·.1)), alts.foldl (fun f p => jfUnion f p.2) (d.elim [] (·.2)))
  | .inc y n k => let (k, fj) := k (); (.inc y n k, fj)
  | .dec y k => let (k, fj) := k (); (.dec y k, fj)
  | .jmp j _ => (c, [j])
  | .ret _ | .unreachable => (c, [])) () c

def prune (c : Code) : Code := (pruneF c).1

def decl (p : Program) (records : Records) (owned : Expr → List Var) (unowned : HashSet Var) (binders : List (Var × Place.TL)) (d : Decl)
    (taken : List (Var × Var) := []) : Decl :=
  let tys : HashMap Var Ty := (Place.lays (d.params ++ binders)).foldl (fun m (x, t) => m.insert x t) {}
  let shape (x : Var) (cidx : Nat) : Option Shape :=
    let sh := match tys[x]? with
      | some (.adt n) => (p.adt? n).bind fun (a : AdtInfo) => (a.ctors.find? fun (c : Rec) => c.cidx == cidx).map fun (c : Rec) => (c.place.1.objs, c.place.1.usize, c.place.1.ssize)
      | some .obj => d.shapes.findSome? fun (e : Var × ShapeFact) => match e with | (y, .ctor c objs usize ssize) => if y == x && c == cidx then some (objs, usize, ssize) else none | _ => none
      | none | some .bool | some .u8 | some .u16 | some .u32 | some .u64 | some .usize | some .f64 | some .f32 | some .int | some (.struct ..) | some (.arr ..) | some (.sum ..) | some .u128 => none
    sh.filter (· != (0, 0, 0))
  let ownedVar (x : Var) := !unowned.contains x && (tys[x]?.any fun t => t == .obj || t matches .adt _)
  let next := (d.params ++ binders).foldl (fun n (x, _) => max n (x + 1)) (d.tabMax + 1)
  let par := taken.foldl (fun m (x, a) => m.insert x a) (parents {} d.body)
  let rec anc (fuel : Nat) (x : Var) : List Var := match fuel, par[x]? with
    | fuel + 1, some p => p :: anc fuel p
    | _, _ => []
  let body := (R owned ownedVar shape (anc par.size) (mksOf {} d.body) records d.params d.body).run' next
  { d with body := prune (dropMks body) }

def take (l i x : Var) (c : Code) : Option Code := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let w t ct e (k0, k) => match e with
    | .reset n y mv =>
      if y.var == x && !mv.any (·.1 == i) && !mv.any (·.2.var == l) then some (.let w t ct (.reset n y ((i, .of l) :: mv)) k0)
      else if l == y.var || mv.any (·.2.var == l) then none else (k ()).map (.let w t ct e ·)
    | _ => if (Expr.vars e).contains l then none else (k ()).map (.let w t ct e ·)
  | .inc y n (_, k) => if y == l then none else (k ()).map (.inc y n ·)
  | .dec y (_, k) => if y == l then none else (k ()).map (.dec y ·)
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable => none) () c

theorem take_let : take l i x (.let w t ct e k) = match e with
    | .reset n y mv =>
      if y.var == x && !mv.any (·.1 == i) && !mv.any (·.2.var == l) then some (.let w t ct (.reset n y ((i, .of l) :: mv)) k)
      else if l == y.var || mv.any (·.2.var == l) then none else (take l i x k).map (.let w t ct (.reset n y mv) ·)
    | _ => if (Expr.vars e).contains l then none else (take l i x k).map (.let w t ct e ·) := by
  delta take; rw [Code.walkP_eq]; cases e <;> rfl
theorem take_inc : take l i x (.inc y n k) = if y == l then none else (take l i x k).map (.inc y n ·) := by
  delta take; rw [Code.walkP_eq] <;> rfl
theorem take_dec : take l i x (.dec y k) = if y == l then none else (take l i x k).map (.dec y ·) := by
  delta take; rw [Code.walkP_eq] <;> rfl
theorem take_jp : take l i x (.jp j ps jc b k) = none := by delta take; rw [Code.walkP_eq] <;> rfl
theorem take_jmp : take l i x (.jmp j xs) = none := by delta take; rw [Code.walkP_eq] <;> rfl
theorem take_cases : take l i x (.cases y alts d) = none := by delta take; rw [Code.walkP_eq] <;> rfl
theorem take_ret : take l i x (.ret y) = none := by delta take; rw [Code.walkP_eq] <;> rfl
theorem take_unreachable : take l i x .unreachable = none := by delta take; rw [Code.walkP_eq] <;> rfl

attribute [irreducible, hpl_eqns take_let take_inc take_dec take_jp take_jmp take_cases take_ret take_unreachable] take

theorem nodeCount_take {l i x : Var} {k k' : Code} (h : take l i x k = some k') : k'.nodeCount = k.nodeCount ∧ incN k' = incN k := by
  induction k generalizing k' with
  | «let» w t ct e k ih =>
    rw [take_let] at h
    split at h
    · split at h
      · cases h; simp [Code.nodeCount, incN]
      · split at h
        · cases h
        · obtain ⟨k'', h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih h1; simp_all [Code.nodeCount, incN]
    · split at h
      · cases h
      · obtain ⟨k'', h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih h1; simp_all [Code.nodeCount, incN]
  | inc y n k ih =>
    rw [take_inc] at h; split at h
    · cases h
    · obtain ⟨k'', h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih h1; simp_all [Code.nodeCount, incN]
  | dec y k ih =>
    rw [take_dec] at h; split at h
    · cases h
    · obtain ⟨k'', h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih h1; simp_all [Code.nodeCount, incN]
  | jp | jmp | cases | ret | unreachable => simp [take] at h

theorem moveIncs_lt {projs : HashMap Var (Nat × Var)} {l : Var} {n : Nat} {k k' : Code}
    (h : (projs[l]?.bind fun (i, x) => take l i x k) = some k') : Code.Measure.size.Lt k' (.inc l n k) := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  exact .right _ (by rw [Code.nodeCount_inc, (nodeCount_take h).1]; omega)

def moveIncs : HashMap Var (Nat × Var) → Code → Code :=
  Code.rewriteAgain Code.Measure.size (fun projs c rec => match c, rec with
    | .let y t ct e k, rec =>
      let projs := match e with | .proj (.obj i) x => projs.insert y (i, x.var) | _ => projs
      .let y t ct e (rec projs ⟨k, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩)
    | .inc l n k, rec =>
      match h : projs[l]?.bind fun (i, x) => take l i x k with
      | some k' => if n == 1 then rec projs ⟨k', moveIncs_lt h⟩ else .inc l (n - 1) (rec projs ⟨k', moveIncs_lt h⟩)
      | none => .inc l n (rec projs ⟨k, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩)
    | c, rec => catchall% Code.Measure.size.descend (m := Id) {} projs c fun r a => pure (rec r a))

@[expose] def incM : Code.Measure where
  key := incN
  key_le c a h := by
    cases c with
    | «let» => simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; rw [incN_let]; exact Nat.le_refl _
    | jp =>
      simp only [Code.out, Code.F.children, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rw [incN_jp] <;> omega
    | jmp => simp [Code.out, Code.F.children] at h
    | cases x alts d =>
      simp only [Code.out, Code.F.children, List.mem_append, List.mem_map] at h
      rcases h with ⟨p, hp, rfl⟩ | h
      · exact incN_alt hp x d
      · exact incN_dflt (Option.mem_toList.1 h ▸ rfl) x alts
    | ret => simp [Code.out, Code.F.children] at h
    | unreachable => simp [Code.out, Code.F.children] at h
    | inc => simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; rw [incN_inc]; omega
    | dec => simp only [Code.out, Code.F.children, List.mem_singleton] at h; subst h; rw [incN_dec]; exact Nat.le_refl _

def resets (c : Code) : List (Var × Var) := c.collect fun
  | .let w _ _ (.reset _ x _) _ => [(w, x.var)]
  | _ => []

def cellFields (x : Var) : Expr → List (Var × Slot × Var)
  | .proj s y => [(y.var, s, x)]
  | .ctor _ _ _ _ fs | .reuse _ _ _ _ _ _ fs => fs.map fun (s, z) => (x, s, z.var)
  | .lit .. | .var .. | .call .. | .prim .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .wide .. => []

def tokens (c : Code) : List Var := c.collect fun
  | .let x _ _ (.reset ..) _ => [x]
  | _ => []

end Hpl.Reuse
