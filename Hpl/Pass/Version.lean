module

public import Hpl.Front.Again
import Hpl.Front.CodeKit
import Hpl.Front.ExprView
import Hpl.Front.Fresh
import Hpl.Front.Par
import Hpl.Pass.Prune
import Gear.Fix
import Gear.Graph
public import Hpl.Pass.PassM
public import Hpl.Pass.Narrow
public import Hpl.Front.IRUtil
public import Hpl.Pass.VersionBase
import Hpl.Pass.Fields
public import Hpl.Pass.CallPat
import Hpl.Front.IRUtil
import Std.Data.DTreeMap.Internal.Operations
import Gear.Dedup
import Hpl.Pass.Place
public import Hpl.Pass.Extract
open Gear

public section

namespace Hpl.Version

open Std (HashMap HashSet)

inductive SE where
  | lit (n : Nat)
  | var (p : Var)
  | add (a b : SE)
  | mul (a b : SE)
  | sub (a b : SE)
  deriving BEq, Repr, Inhabited, Hashable

def SE.max (b : Nat) : SE → Nat
  | .lit n => n
  | .var _ => b
  | .add x y => x.max b + y.max b
  | .mul x y => x.max b * y.max b
  | .sub x _ => x.max b

def SE.fits (bits b : Nat) : SE → Bool
  | .lit n => n ≤ Narrow.smallMaxOn bits
  | .var _ => b ≤ Narrow.smallMaxOn bits
  | e@(.add x y) | e@(.mul x y) | e@(.sub x y) => e.max b ≤ Narrow.smallMaxOn bits && x.fits bits b && y.fits bits b

def SE.str : SE → String
  | .lit n => toString n
  | .var p => s!"x_{p}"
  | .add x y => s!"({x.str}+{y.str})"
  | .mul x y => s!"{x.str}*{y.str}"
  | .sub x y => s!"({x.str}-{y.str})"

def SE.vars : SE → List Var
  | .lit _ => []
  | .var p => [p]
  | .add x y | .mul x y | .sub x y => x.vars ++ y.vars

def unpackedName (f : Lean.Name) : Lean.Name := Made.unpacked.name f

private abbrev RangeInfo := Decl × Thunk Fields.Index

private def unpackable (info : List RangeInfo) : HashSet (Lean.Name × Nat) :=
  let decls : HashMap Lean.Name RangeInfo := info.foldl (fun m a => m.insert a.1.name a) {}
  let seeds : HashSet (Lean.Name × Nat) := info.foldl (init := {}) fun s (d, _) =>
    let ranges := d.ranges
    d.params.zipIdx.foldl (fun s ((x, _), i) => if ranges.contains x then s.insert (d.name, i) else s) s
  Fix.gfp seeds.toList fun s (f, i) => match decls[f]? with
    | some (d, ix) => (ix.get.uses.getD d.formals[i]!.x []).all (Fields.Use.ok true (fun g j => s.contains (g, j)) (fun _ _ => false) false (· matches .obj _))
    | none => false

def rangeElim (p : Program) : Except String (Program × Array Event) := do
  if !p.decls.any (fun d => d.params.any (·.2.facts.range)) then return (p, #[])
  let info : List RangeInfo := p.decls.map fun d => (d, Thunk.mk fun _ => Fields.Index.of d.body)
  let U := unpackable info
  let G := Place.Types.ofProgram p
  let calls : HashMap Lean.Name (Lean.Name × List (Nat × List Fields.Want)) ← info.foldlM (init := {}) fun m (d, ix) => do
    let pos ← d.params.zipIdx.filterMapM fun ((x, t), i) => do
      unless U.contains (d.name, i) do return none
      let ws ← Fields.dataWants p.datas (ix.get.reads x) G t
      return if ws.isEmpty then none else some (i, ws)
    return if pos.isEmpty then m else m.insert d.name (unpackedName d.name, pos)
  let c : Fields.Ctx := { calls }
  let calling (d : Decl) (ix : Thunk Fields.Index) : Bool :=
    if calls.isEmpty then false
    else if d.params.any (·.2.facts.range) then ix.get.callsRev.any (calls.contains ·.1)
    else d.body.any fun | .let _ _ _ (.call g _) _ => calls.contains g | _ => false
  let mut out := #[]
  let mut log : Array Event := #[]
  for (d, ix) in info do
    let pos := ((calls[d.name]?).map (·.2)).getD []
    if pos.isEmpty && !calling d ix then
      out := out.push d
    else
      let ((body, extra), st) := (do
        if pos.isEmpty then return (← Fields.rw c {} d.body, none)
        let (ps, fields) ← Fields.splitFormals d.formals pos
        let ub ← Fields.rw c { fields } d.body
        let u : Decl := { name := unpackedName d.name, formals := ps.map (fun p => { p with tl := { p.tl with facts := { p.tl.facts with nat := false, range := false } } }), ret := d.ret.keepHint (!·.tupOnly), body := ub, internal := d.internal, made := (d.name, .unpacked) :: d.made }
        return (← Fields.wrapper c d, some u) : Fields.N (Code × Option Decl)).run { next := Decl.firstVar d }
      if st.failed then throw s!"leaner: range: failed to rebuild split fields in `{d.name}`"
      out := out.push { d with body }
      if let some u := extra then
        out := out.push u
        log := log.push (.unpacked d.name (pos.map fun (i, _) => d.formals[i]!.x) u.name)
    for x in d.ranges do
      unless pos.any (d.formals[·.1]!.x == x) do log := log.push (.escapes d.name x)
  return (p.withDecls out.toList, log)

structure Guard where
  bound : SE
  arr : Var
  sizeFn : Lean.Name
  deriving BEq

structure Ctx where
  sym : Narrow.Facts Var SE := {}
  ub : Narrow.Facts Var SE := {}
  upper : Narrow.Facts Var (Var × Bool) := {}
  cmps : Narrow.Facts Var (Var × SE × Bool) := {}
  sizeOf : Narrow.Facts Var Var := {}
  sizes : Narrow.Facts Var (Var × Lean.Name) := {}
  lag : HashMap Var Var := {}
  neqs : Narrow.Facts Var (Var × SE) := {}
  mulOf : Narrow.Facts Var Var := {}

private def Ctx.meetSince (base a b : Ctx) : Ctx :=
  { sym := a.sym.agreeSince b.sym base.sym
    ub := a.ub.agreeSince b.ub base.ub
    upper := a.upper.agreeSince b.upper base.upper
    cmps := a.cmps.agreeSince b.cmps base.cmps
    sizeOf := a.sizeOf.agreeSince b.sizeOf base.sizeOf
    sizes := a.sizes.agreeSince b.sizes base.sizes
    lag := a.lag
    neqs := a.neqs.agreeSince b.neqs base.neqs
    mulOf := a.mulOf.agreeSince b.mulOf base.mulOf }

def Ctx.meet (a b : Ctx) : Ctx := Ctx.meetSince {} a b

structure VSt where
  bits : Nat
  next : Nat
  guards : Array Guard := #[]
  relations : Array (Var × Var × Bool) := #[]
  hoisted : Nat := 0
  jumps : HashMap JoinId (List (Ctx × List Var)) := {}
  reused : Bool := false
  checks : Array (SE × Bool) := #[]

def VSt.agrees (st : VSt) (B : Nat) : Bool :=
  st.checks.all fun (e, fits) => e.fits st.bits B == fits

abbrev VersionM := StateM VSt

private def checkFits (B : Nat) (e : SE) : VersionM Bool := do
  let fits := e.fits (← get).bits B
  modify fun s => { s with checks := s.checks.push (e, fits) }
  return fits

instance : Supply .var VSt := { get := VSt.next, set := fun s n => { s with next := n } }

def Ctx.bound (c : Ctx) (x : Var) : Option SE :=
  c.sym[x]? <|> c.ub[x]? <|> (c.lag[x]?.bind fun j => c.sym[j]? <|> c.ub[j]?)

def SE.le (a b : SE) : Bool :=
  a == b || (match a with | .sub x _ => x.le b | _ => false) || (match b with | .add x y => a.le x || a.le y | _ => false)

private def SE.maxArgs : SE → List SE
  | e@(.add a b) =>
    match difference a b <|> difference b a with
    | some (x, y) => [x, y]
    | none => [e]
  | e => [e]
where
  difference : SE → SE → Option (SE × SE)
    | .sub x y, z => if y == z then some (x, y) else none
    | _, _ => none

def addGuard (g : Guard) : VersionM Unit :=
  modify fun s =>
    let covers (h g : Guard) := h.arr == g.arr && h.sizeFn == g.sizeFn && g.bound.le h.bound
    let guards := g.bound.maxArgs.foldl (init := s.guards) fun guards bound =>
      let g := { g with bound }
      if guards.any (covers · g) then guards else (guards.filter (!covers g ·)).push g
    { s with guards, hoisted := s.hoisted + 1 }

abbrev Leaf := {p : List Var × List (Var × Place.TL × Bool × Expr) × Operand // p.2.1.all (fun q => !(q.2.2.2 matches .call ..)) = true}

theorem noCall_substExpr (ren : HashMap Var Operand) (e : Expr) : (substExpr ren e matches .call ..) = (e matches .call ..) := by
  cases e <;> simp [substExpr, Expr.mapOps]
  all_goals (rename_i c _; rcases c with ⟨_, _, _, _ | _, _⟩ <;> rfl)

theorem leaf?_noCall : ∀ {c : Code} {ls : List (Var × Place.TL × Bool × Expr)} {r : Operand}, leaf? c = some (ls, r) → ls.all (fun q => !(q.2.2.2 matches .call ..)) = true
  | .let x t _ e k, ls, r, h => by
    cases e <;> simp only [leaf?, Option.map_eq_some_iff, reduceCtorEq] at h <;> (obtain ⟨⟨ls', r'⟩, h1, h2⟩ := h; cases h2; simp [leaf?_noCall h1])
  | .ret _, ls, r, h => by simp only [leaf?, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | .jp .., _, _, h | .jmp .., _, _, h | .cases .., _, _, h | .unreachable, _, _, h | .inc .., _, _, h | .dec .., _, _, h => by simp [leaf?] at h

def leafOut (ren : HashMap Var Operand) : List (Var × Place.TL × Bool × Expr) → List Var → HashMap Var Operand × List (Var × Place.TL × Bool × Expr)
  | (y, t, ct, e') :: ls, y' :: ys => let r := leafOut (ren.insert y (.of y')) ls ys; (r.1, (y', t, ct, substExpr ren e') :: r.2)
  | _, _ => (ren, [])

theorem leafOut_noCall : ∀ {ren : HashMap Var Operand} {ls : List (Var × Place.TL × Bool × Expr)} {ys : List Var}, ls.all (fun q => !(q.2.2.2 matches .call ..)) = true →
    (leafOut ren ls ys).2.all (fun q => !(q.2.2.2 matches .call ..)) = true
  | ren, (y, t, ct, e') :: ls, y' :: ys, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [leafOut, List.all_cons, Bool.and_eq_true, noCall_substExpr]
    exact ⟨h.1, leafOut_noCall h.2⟩
  | _, [], _, _ => by simp [leafOut]
  | _, _ :: _, [], _ => by simp [leafOut]

def fastLet (f : Lean.Name) (B : Nat) (leaves : HashMap Lean.Name Leaf) (c : Ctx) (x : Var) (ty : Place.TL) (ct : Bool) (e : Expr) (k : Code)
    (rec : Ctx → Code.Measure.Below Code.Measure.calls (.let x ty ct e k) → VersionM Code) : VersionM Code := do
  match _he : e with
  | .prim g xs =>
    let c := match Bounds.preserving.lookup g with
      | some i => match xs[i]?.bind (c.sizeOf[·.var]?) with | some p => { c with sizeOf := c.sizeOf.insert x p } | none => c
      | none => c
    let c := if sizeFns.contains g then
        match xs.getLast?.bind (c.sizeOf[·.var]?) with | some p => { c with sizes := c.sizes.insert x (p, g) } | none => c
      else c
    if let some op := checkedOps.find? (fun op => op.checked == g && xs.length == op.arity) then
      let bounds := op.indices.mapM fun i => xs[i]?.bind (c.bound ·.var)
      if let (some p, some bs) := (xs[op.owner]?.bind (c.sizeOf[·.var]?), bounds) then
        if ← bs.allM (checkFits B) then
          for bound in bs do addGuard { bound, arr := p, sizeFn := op.sizeFn }
          let h ← fresh
          return .let h (.erased) false (.lit .erased) (.let x ty ct (op.apply xs h) (← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩))
    return .let x ty ct e (← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩)
  | .call g xs =>
    match if g == f then none else leaves[g]? with
    | some ⟨(ps, ls, r), hls⟩ =>
      let ys ← ls.mapM fun q => if q.1 == r.var then pure x else fresh
      let lo := leafOut ((ps.zip xs).foldl (fun m (p, a) => m.insert p a) {}) ls ys
      let out := if !ls.any (·.1 == r.var) then lo.2 ++ [(x, ty, ct, .var (substOp lo.1 r))] else lo.2
      have hout : out.all (fun q => !(q.2.2.2 matches .call ..)) = true := by
        have h0 := leafOut_noCall (ren := (ps.zip xs).foldl (fun m (p, a) => m.insert p a) {}) (ys := ys) hls
        simp only [out, lo]; split
        · simp only [List.all_append, List.all_cons, List.all_nil, Bool.not_false, Bool.and_true]; exact h0
        · exact h0
      have := Code.calls_wrapLets (k := k) hout
      return ← rec c ⟨Code.wrapLets out k, .left _ _ (by
        subst _he
        show (Code.wrapLets out k).calls.length < (Code.let x ty ct (.call g xs) k).calls.length
        rw [this]; exact Code.calls_lt_call)⟩
    | none => return .let x ty ct e (← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩)
  | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => return .let x ty ct e (← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩)

def fast (f : Lean.Name) (B : Nat) (leaves : HashMap Lean.Name Leaf) : Ctx → Code → VersionM Code :=
  Code.rewriteAgain Code.Measure.calls fun c code rec => match code, rec with
  | .let x ty ct e k, rec => do
    let go (c' : Ctx) : VersionM Code := rec c' ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩
    let sym2 (op : SE → SE → SE) (a b : Var) : Ctx :=
      match c.sym[a]?, c.sym[b]? with
      | some ea, some eb => { c with sym := c.sym.insert x (op ea eb) }
      | _, _ => match c.bound a, c.bound b with
        | some ea, some eb => { c with ub := c.ub.insert x (op ea eb) }
        | _, _ => c
    match _he : e with
    | .lit (.nat n) => return .let x ty ct e (← go { c with sym := c.sym.insert x (.lit n) })
    | .var y =>
      let c := { c with
        sym := (c.sym[y.var]?.map (c.sym.insert x ·)).getD c.sym, ub := (c.ub[y.var]?.map (c.ub.insert x ·)).getD c.ub
        upper := (c.upper[y.var]?.map (c.upper.insert x ·)).getD c.upper
        cmps := (c.cmps[y.var]?.map (c.cmps.insert x ·)).getD c.cmps, sizeOf := (c.sizeOf[y.var]?.map (c.sizeOf.insert x ·)).getD c.sizeOf
        sizes := (c.sizes[y.var]?.map (c.sizes.insert x ·)).getD c.sizes }
      return .let x ty ct e (← go c)
    | .prim g [a, b] =>
      let o := Prim.numOp? .nat g
      if o == some .add then return .let x ty ct e (← go (sym2 .add a.var b.var))
      if o == some .mul then
        let c' := sym2 .mul a.var b.var
        let c' := match c.sym[a.var]?, c.sym[b.var]? with
          | some (.lit n), none => if n ≥ 1 then { c' with mulOf := c'.mulOf.insert x b.var } else c'
          | none, some (.lit n) => if n ≥ 1 then { c' with mulOf := c'.mulOf.insert x a.var } else c'
          | _, _ => c'
        return .let x ty ct e (← go c')
      if o == some .sub then
        let c' := match c.sym[a.var]?, c.sym[b.var]?, c.bound a.var with
          | some ea, some eb, _ => { c with sym := c.sym.insert x (.sub ea eb) }
          | _, some eb, some ua => { c with ub := c.ub.insert x (.sub ua eb) }
          | _, _, some ua => { c with ub := c.ub.insert x ua }
          | _, _, _ => c
        return .let x ty ct e (← go c')
      if o == some .decLt || o == some .decLe then
        if o == some .decLt then
          if let (some (p, sz), some ea) := (c.sizes[b.var]?, c.bound a.var) then
            if ← checkFits B ea then
              addGuard { bound := ea, arr := p, sizeFn := sz }
              return .let x ty ct (.lit (.bool true)) (← go c)
        if let (some (p, strict), some (.var q)) := (c.upper[a.var]?, c.sym[b.var]?) then
          let need := !strict && o == some .decLt
          unless p == q && need do
            if p != q then modify fun s =>
              let rel := (p, q, need)
              { s with
                relations := if s.relations.contains rel then s.relations else s.relations.push rel
                hoisted := s.hoisted + 1 }
            return .let x ty ct (.lit (.bool true)) (← go c)
        if let some eb := c.sym[b.var]? then
          return .let x ty ct e (← go { c with cmps := c.cmps.insert x (a.var, eb, o == some .decLt) })
      if o == some .decEq then
        match c.sym[b.var]?, c.sym[a.var]? with
        | some eb, none => return .let x ty ct e (← go { c with neqs := c.neqs.insert x (a.var, eb) })
        | none, some ea => return .let x ty ct e (← go { c with neqs := c.neqs.insert x (b.var, ea) })
        | _, _ => pure ()
      fastLet f B leaves c x ty ct e k rec
    | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.erased) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .prim .. | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => fastLet f B leaves c x ty ct e k rec
  | .jp j ps jc b k, rec => do
    modify fun s => if s.reused || !s.jumps.contains j then s else { s with reused := true }
    let k' ← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩
    let st ← get
    let js := st.jumps.getD j []
    let cb := match js with
      | (d, _) :: ds => ds.foldl (fun a b => Ctx.meetSince (if st.reused then {} else c) a b.1) d
      | [] => c
    let common {α} [BEq α] (get : Ctx → Narrow.Facts Var α) (i : Nat) : Option α :=
      match js with
      | (c0, xs0) :: rest =>
        let arg (ci : Ctx) (xs : List Var) : Option α := xs[i]?.bind fun v => (get ci)[v]?
        (arg c0 xs0).filter fun v => rest.all fun (ci, xs) => arg ci xs == some v
      | [] => none
    let cb := ps.zipIdx.foldl (init := cb) fun cb ((y, _), i) =>
      let cb := match common (·.sizeOf) i with | some v => { cb with sizeOf := cb.sizeOf.insert y v } | none => cb
      let cb := match common (·.sym) i with | some v => { cb with sym := cb.sym.insert y v } | none => cb
      match common (·.sizes) i with | some v => { cb with sizes := cb.sizes.insert y v } | none => cb
    return .jp j ps jc (← rec cb ⟨b, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩) k'
  | .jmp j xs, _ => do
    modify fun s => { s with jumps := s.jumps.insert j ((c, xs.map (·.var)) :: (s.jumps[j]?).getD []) }
    return .jmp j xs
  | .cases x alts d, rec => do
    let learn (t : Nat) : Ctx := match t, c.cmps[x.var]? with
      | 1, some (j, s, strict) =>
        let c := match s with
          | .var p => if c.sym.contains j then c else { c with upper := c.upper.insert j (p, strict) }
          | _ => c
        let e := if strict then SE.sub s (.lit 1) else s
        let c := if c.bound j |>.isSome then c else { c with ub := c.ub.insert j e }
        match c.mulOf[j]? with
        | some i => if c.bound i |>.isSome then c else { c with ub := c.ub.insert i e }
        | none => c
      | 0, none => match c.neqs[x.var]? with
        | some (j, s) => if c.bound j == some s then { c with ub := c.ub.insert j (.sub s (.lit 1)) } else c
        | none => c
      | _, _ => c
    let alts' ← alts.attach.mapM fun ⟨ta, h⟩ => return (ta.1, ← rec (learn ta.1) ⟨ta.2, Code.Measure.calls.child (by
      simp only [Code.out, Code.F.children, List.mem_append, List.mem_map]; exact .inl ⟨ta, h, rfl⟩)⟩)
    let d' ← match _hd : d with
      | some a => some <$> rec c ⟨a, Code.Measure.calls.child (by subst _hd; simp [Code.out, Code.F.children])⟩
      | none => pure none
    return .cases x alts' d'
  | .inc x n k, rec => return .inc x n (← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩)
  | .dec x k, rec => return .dec x (← rec c ⟨k, Code.Measure.calls.child (by simp [Code.out, Code.F.children])⟩)
  | k@(.ret ..), _ | k@.unreachable, _ => return k

def evalSE (small : HashMap Var Var) : SE → M (List (Var × Place.TL × Expr) × Var)
  | .lit n => do let x ← fresh; return ([(x, Place.TL.usize, .lit (.int .usize n))], x)
  | .var p => return ([], small.getD p p)
  | .add a b => do let (la, xa) ← evalSE small a; let (lb, xb) ← evalSE small b; bin .add la xa lb xb
  | .mul a b => do let (la, xa) ← evalSE small a; let (lb, xb) ← evalSE small b; bin .mul la xa lb xb
  | .sub a b => do let (la, xa) ← evalSE small a; let (lb, xb) ← evalSE small b; bin .sub la xa lb xb
where
  bin (op : ArithOp) (la : List (Var × Place.TL × Expr)) (xa : Var) (lb : List (Var × Place.TL × Expr)) (xb : Var) : M (List (Var × Place.TL × Expr) × Var) := do
    let x ← fresh
    return (la ++ lb ++ [(x, Place.TL.usize, .arith op (.of xa) (.of xb))], x)

def kept (t : Narrow.Tally) : Nat := t.kept

def keptW (t : Narrow.Tally) : Nat := t.kept + t.weakCmp

def bounds (bits : Nat) : List Nat := [2 ^ (bits - 2), 2 ^ (bits / 2 - 1), 2 ^ (5 * bits / 16)]

def folded (t : Narrow.Tally) : Nat := t.folded

def sizeB (bits : Nat) : Nat := 2 ^ (bits - 3)

def pow2 (bits b : Nat) : String := if b == Narrow.smallMaxOn bits then s!"2^{bits - 1}-1" else s!"2^{Nat.log2 b}"

abbrev VersionOut := List Decl × List (Lean.Name × List (Var × Nat) × List (Var × Nat)) × String × Option (Lean.Name × Lean.Name × List (Nat × Nat) × List Narrow.Entry) × List (Lean.Name × List Narrow.Entry)

abbrev DeclM := ExceptT Reason Narrow.A

private abbrev CounterSteps := Array (Option Int)

private def stepVectors (d : Decl) (defs : HashMap Var Expr) : List CounterSteps :=
  let lit (x : Var) := match defs[x]? with | some (.lit (.nat n)) => some n | _ => none
  let learn (m : HashMap Var Nat) (x : Var) (tag : Nat) := Id.run do
    let some (.prim f [a, b]) := defs[x]? | return m
    let lower (y : Var) := (lit y).getD (m.getD y 0)
    let raise (y : Var) (n : Nat) := m.insert y (max n (lower y))
    match Prim.numOp? .nat f, tag with
    | some .decLt, 1 => return raise b (lower a + 1)
    | some .decLt, 0 => return raise a (lower b)
    | some .decLe, 1 => return raise b (lower a)
    | some .decLe, 0 => return raise a (lower b + 1)
    | some .decEq, 1 => return (raise b (lower a)).insert a (max (lower a) (lower b))
    | some .decEq, 0 =>
      if lit a == some 0 then return raise b 1
      if lit b == some 0 then return raise a 1
      return m
    | _, _ => return m
  let delta (m : HashMap Var Nat) (x y : Var) : Option Int := do
    if x == y then return 0
    let .prim f [a, b] ← defs[y]? | none
    match Prim.numOp? .nat f with
    | some .add =>
      if a.var == x then return Int.ofNat (← lit b)
      if b.var == x then return Int.ofNat (← lit a)
      none
    | some .sub =>
      let k ← lit b
      guard (a.var == x && k ≤ m.getD x 0)
      return -Int.ofNat k
    | _ => none
  Code.walk (ρ := HashMap Var Nat) (fun m c fc => match fc with
    | .let _ _ _ (.call f xs) k =>
      if f == d.name && c.tailLet then [((d.formals.zip xs).map fun (p, a) => delta m p.x a).toArray] else k m
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k m
    | .jp _ _ _ b k => b m ++ k m
    | .cases x alts other =>
      let rest := match alts with | [(t, _)] => if t < 2 then learn m x (1 - t) else m | _ => m
      alts.flatMap (fun (t, k) => k (learn m x t)) ++ other.toList.flatMap (· rest)
    | .jmp .. | .ret _ | .unreachable => []) {} d.body

private def counterWeights (d : Decl) : List (Nat × Nat × Nat) := Id.run do
  let positions := d.formals.zipIdx.filterMap fun (p, i) =>
    if p.tl.key == .natTy && p.tl.lay == .obj then some i else none
  if positions.length < 2 then return []
  let rows := stepVectors d (lets {} d.body)
  let up := positions.filter fun i => rows.any fun r => r[i]?.join.any (· > 0)
  let down := positions.filter fun j => rows.any fun r => r[j]?.join.any (· < 0)
  let weight (i j : Nat) : Option Nat := do
    let row ← rows.find? fun r => r[i]?.join.any (· > 0)
    let a ← row[i]?.join
    let b ← row[j]?.join
    guard (b < 0)
    let w := a.toNat / b.natAbs
    guard (w > 0 && rows.all fun r => match r[i]?.join, r[j]?.join with
      | some u, some v => u ≥ 0 && u + w * v == 0
      | _, _ => false)
    return w
  return up.filterMap fun i =>
    let rates := down.filterMap fun j => (weight i j).map (·, j)
    (rates.mergeSort (fun a b => a.1 ≤ b.1)).head?.map fun (w, j) => (i, j, w)

private def balance (d : Decl) (used : Thunk (HashSet Lean.Name)) (exts : HashMap Lean.Name ExtFn) : Decl × List Decl := Id.run do
  let pairs := (counterWeights d).filter fun (_, _, w) => w == 1 || exts.contains `Nat.mul
  if pairs.isEmpty then return (d, [])
  let name := Gear.Fresh.pick used.get (Made.loop.name d.name)
  let mut enter := []
  let mut restore := []
  let mut totals : HashMap Nat Var := {}
  let mut ps := d.formals
  let mut n := Decl.firstVar d
  for (i, j, w) in pairs do
    let p := d.formals[i]!
    let y := d.formals[j]!.x
    let mut term := y
    if w != 1 then
      let scale := [(n, Place.TL.nat, Expr.lit (.nat w)), (n + 1, Place.TL.nat, Expr.prim `Nat.mul [.of n, .of y])]
      enter := enter ++ scale
      restore := restore ++ scale
      term := n + 1
      n := n + 2
    enter := enter ++ [(n, Place.TL.nat, .prim `Nat.add [.of p.x, .of term])]
    restore := restore ++ [(p.x, p.tl, .prim `Nat.sub [.of n, .of term])]
    ps := ps.set i { p with x := n, tl := .natParam }
    totals := totals.insert i n
    n := n + 1
  let body := Code.mapVars { use := fun u a => match u with
    | .arg _ (.call g _) _ i true => if g == d.name then (totals[i]?.map Operand.of).getD a else a
    | _ => a } d.body
  let loop := { d with name, formals := ps, internal := true, made := (d.name, .loop) :: d.made, body := Code.wrapPlain restore (renameSelf d.name name body) }
  let call := Code.let n (d.ret.produced d.ret.lay) false (.call name (ps.map (Operand.of ·.x))) (.ret (.of n))
  return (loop, [Check.prune { d with body := Code.wrapPlain enter call }])

private structure Cost where
  kept : Nat
  hoisted : Nat
  exits : Nat

private def Cost.improves (a b : Cost) : Bool :=
  a.exits ≤ b.exits && a.kept ≤ b.kept && a.hoisted ≥ b.hoisted &&
    (a.exits < b.exits || a.kept < b.kept || a.hoisted > b.hoisted)

private def versionDeclM (bits : Nat) (leaves : HashMap Lean.Name Leaf) (callers : HashMap Lean.Name (List (Lean.Name × HashMap Var Expr × List Var))) (exts : HashMap Lean.Name ExtFn) (modes : Bool) (d : Decl) (inPlace : Bool := true) (gw : Bool := true) (elems : List Nat := []) : DeclM (VersionOut × Cost) := do
  let calls := (selfTail d.name d.body).map (·.map (·.var))
  let pos := List.range d.formals.length
  let inv := pos.filter fun i => calls.all (·[i]? == some d.formals[i]!.x)
  let invVars := inv.map (d.formals[·]!.x)
  let orig := sizeOriginsJ (d.params.foldl (fun m (x, _) => m.insert x x) {}) d.body
  let sizeInv := pos.filter fun i => d.formals[i]!.tl.lay == .obj && calls.all fun xs => (xs[i]?.bind (orig[·]?)) == some d.formals[i]!.x
  let c0 : Ctx := {
    sym := invVars.foldl (fun m x => m.insert x (.var x)) {}
    sizeOf := sizeInv.foldl (fun m i => m.insert d.formals[i]!.x d.formals[i]!.x) {} }
  let kw := if calls.isEmpty then kept else keptW
  let base := kw (← Narrow.solve d [] [] []).tally
  if calls.isEmpty && base == 0 then throw .noNat
  let defs := lets {} d.body
  let subs := Thunk.mk fun _ => subArgs d.body
  let outside := (callers.getD d.name []).reverse.filterMap fun (g, m, xs) => if g == d.name then none else some (m, xs)
  let lows : List (Var × Nat) := if calls.isEmpty || outside.isEmpty then [] else
    (pos.filter (!inv.contains ·)).filterMap fun i =>
      let j := d.formals[i]!.x
      let grows := calls.all fun xs => match xs[i]?.bind (defs[·]?) with | some (Expr.prim g [j', _]) => Prim.numOp? .nat g == some .add && j'.var == j | _ => false
      let ks := subs.get.filterMap fun (a, b) => if a == j then (match defs[b]? with | some (Expr.lit (.nat k)) => some k | _ => none) else none
      let entry := outside.filterMap fun (m, xs) => match xs[i]?.bind (m[·]?) with | some (Expr.lit (.nat k)) => some k | _ => none
      match ks.max?, entry.min? with
      | some K, some e => if grows && K ≤ e then some (j, K) else none
      | _, _ => none
  let writes := writesTo orig (sizeInv.filterMap fun i => let p := d.formals[i]!; if p.borrowed then none else some p.x) d.body
  let steps : List Var :=
    if !writes then [] else
    (pos.filter (!inv.contains ·)).filterMap (fun i =>
      let incs : List (Option (Var × Var)) := calls.map fun xs => match xs[i]?.bind (defs[·]?) with
        | some (Expr.prim g [j, s]) => if Prim.numOp? .nat g == some .add && j.var == d.formals[i]!.x then some (j.var, s.var) else none
        | _ => none
      match incs with
      | some (_, s) :: _ => if invVars.contains s && incs.all (· == some (d.formals[i]!.x, s)) then some s else none
      | _ => none) |> dedup
  let first := Decl.firstVar d
  let ones := steps.zipIdx.map fun (s, k) => (s, first + k)
  let ren : HashMap Var Var := ones.foldl (fun m (s, o) => m.insert s o) {}
  let body0 := ones.foldr (fun (_, o) b => .let o (Place.TL.nat) false (.lit (.nat 1)) b) (Code.mapVars (renameUses d.name ren) d.body)
  let start := first + ones.length
  let natOperands := Narrow.natVars d.body
  let natParams := (d.formals.map (·.x)).filter fun x => !calls.isEmpty && natOperands.contains x
  let ranges := d.ranges
  let changing := natParams.filter fun x => !invVars.contains x && !ranges.contains x
  let candidates := (dedup (d.nats ++ natParams)).filter fun x => !ranges.contains x
  let keeps (fd : Decl) (seed : List (Var × Nat)) : DeclM Bool := do
    let sc := (← Narrow.solve fd seed lows []).selfCalls
    return seed.all fun (x, b) => invVars.contains x || sc.all fun bs => (bs[d.params.findIdx (·.1 == x)]?.bind id).any (· ≤ b)
  let sizeSeed (fd : Decl) (st : VSt) (seed : List (Var × Nat)) : DeclM (List (Var × Nat)) := do
    let t := seed.map fun (x, b) => if st.guards.any (·.bound.vars.contains x) then (x, min b (sizeB bits)) else (x, b)
    let t' := t.map fun (x, b) => if invVars.contains x then (x, b) else (x, min b (sizeB bits))
    if t == seed then return t
    return if (← keeps fd t') then t' else t
  let mut plans : List (Decl × VSt × List Var) := []
  let mut tries := #[]
  for B in bounds bits ++ [Narrow.smallMaxOn bits] do
    let (fd, st, used) ← match plans.find? (fun (_, st, _) => st.agrees B) with
      | some plan => pure plan
      | none =>
        let (body, st) := (fast d.name B leaves c0 body0).run { bits, next := start }
        let fd : Decl := { d.mapFacts (fun _ f => { f with range := false }) with name := fastName d.name, body := renameSelf d.name (fastName d.name) body, made := (d.name, .fast) :: d.made }
        let used := (natArgs fd.body ++ st.guards.toList.flatMap (fun (g : Guard) => g.bound.vars)).filter invVars.contains |> dedup
        let plan := (fd, { st with jumps := {} }, used)
        plans := plan :: plans
        pure plan
    let cand := if B == Narrow.smallMaxOn bits then candidates else dedup (used ++ changing)
    let mut seed := cand.map (·, B)
    let mut settled := none
    for _ in List.range (d.formals.length + 1) do
      let r ← Narrow.solve fd seed lows []
      let bad := seed.filter fun (x, _) =>
        !invVars.contains x && r.selfCalls.any fun bs => !((bs[d.params.findIdx (·.1 == x)]?.bind id).any (· ≤ B))
      if bad.isEmpty then
        settled := some r.tally
        break
      seed := seed.filter fun s => !bad.contains s
    let log ← match settled with
      | some t => pure t
      | none =>
        seed := seed.filter fun (x, _) => invVars.contains x
        pure (← Narrow.solve fd seed lows []).tally
    let useful := B != Narrow.smallMaxOn bits || seed.any (fun (x, _) => !invVars.contains x) || log.summaries > 0
    let kAct : DeclM Nat := do
      if !useful then return 1000000
      let seedT ← sizeSeed fd st seed
      if seedT == seed then return kw log
      return min (kw log) (kw (← Narrow.solve fd seedT lows []).tally)
    tries := tries.push (B, fd, st, if useful then seed else [], kAct, folded log)
  let mut best : Option (Nat × Decl × VSt × List (Var × Nat) × DeclM Nat × Nat) := none
  for t in tries do
    match best with
    | none => best := some t
    | some b =>
      let (ht, hb) := (t.2.2.1.hoisted, b.2.2.1.hoisted)
      let (ft, fb) := (t.2.2.2.2.2, b.2.2.2.2.2)
      let better ← if ht > hb then pure true else if ht == hb then do
          let (kt, kb) := (← t.2.2.2.2.1, ← b.2.2.2.2.1)
          pure (kt < kb || (kt == kb && (ft > fb || (ft == fb && t.1 == Narrow.smallMaxOn bits && ht == 0))))
        else pure false
      best := if better then some t else some b
  let some (B, fd, st, seed0, kAct, _) := best | throw .noBound
  let k ← kAct
  let seedT ← sizeSeed fd st seed0
  let score (sd : List (Var × Nat)) : DeclM Nat := do
    let ents ← if calls.isEmpty then pure [] else Narrow.choose fd sd lows (if gw then min B (sizeB bits) else 0)
    return kw (← Narrow.solve fd sd lows ents).tally
  let seed ← if seedT != seed0 then do
      if (← score seedT) < (← score seed0) then pure seedT else pure seed0
    else pure seed0
  let k ← if seed == seed0 then pure k else do pure (kw (← Narrow.solve fd seed lows []).tally)
  let ents ← if calls.isEmpty then pure [] else Narrow.choose fd seed lows (if gw then min B (sizeB bits) else 0)
  let lagMap : HashMap Var Var := ents.foldl (init := {}) fun m e => match e with | .le p j => m.insert d.formals[p]!.x d.formals[j]!.x | _ => m
  let (fd, st, ents) ← if lagMap.isEmpty then pure (fd, st, ents) else do
      let (body', st') := (fast d.name B leaves { c0 with lag := lagMap } body0).run { bits, next := start }
      let fd' := { fd with body := renameSelf d.name (fastName d.name) body' }
      let ents' ← Narrow.choose fd' seed lows (if gw then min B (sizeB bits) else 0)
      pure (if st'.hoisted > st.hoisted && lagMap.toList.all (fun (a, b) => ents'.any fun e => match e with
          | .le p j => d.formals[p]!.x == a && d.formals[j]!.x == b | _ => false) then (fd', st', ents') else (fd, st, ents))
  let (k, exits) ← if ents.isEmpty then pure (k, 0) else do
    let r ← Narrow.solve fd seed lows ents
    let exits := r.decl.body.calls.countP fun (g, _) => g == slowName d.name
    pure (kw r.tally, exits)
  let plain := (calls.isEmpty || st.hoisted == 0) && k ≥ base
  let excl := inPlace && !(modes && d.hasModes) && !calls.isEmpty && writes
  if plain && !excl then throw (.noGain st.hoisted base k)
  let ents := if calls.isEmpty then ents else ents ++ (elems.filter (· < d.formals.length)).map (Narrow.Entry.col · Narrow.elemCol)
  let colPs := dedup (ents.filterMap fun | .col p _ => some p | _ => none)
  let guards ← st.guards.mapM fun gd => do
    let some se := exts[gd.sizeFn]? | throw (.missingSize gd.sizeFn)
    return (gd, se)
  let disp := (do
    let slow ← fresh
    let bv ← fresh
    let bu ← fresh
    let mut small : HashMap Var Var := {}
    let mut early := []
    let mut tests : List (List (Var × Place.TL × Expr) × Option Var) := []
    for s in steps do
      let (o, g) := (← fresh, ← fresh)
      tests := tests ++ [([(o, Place.TL.nat, Expr.lit (.nat 1)), (g, Place.TL.bool, Expr.natCmp .eq (.of s) (.of o) true)], some g)]
    for (x, b) in seed do
      let g ← fresh
      let u ← fresh
      small := small.insert x u
      let (cu, cv) := (← fresh, ← fresh)
      tests := tests ++ [(if b == B then [(g, Place.TL.bool, Expr.natCmp .le (.of x) (.of bv) true)] else
        [(cu, Place.TL.usize, Expr.lit (.int .usize b)), (cv, Place.TL.nat, Expr.natBox (.of cu)), (g, Place.TL.bool, Expr.natCmp .le (.of x) (.of cv) true)], some g)]
      tests := tests ++ [([(u, Place.TL.natWord .usize, Expr.natSmall .usize (.of x))], none)]
    for (x, K) in lows do
      let (kv, g) := (← fresh, ← fresh)
      let ku ← fresh
      tests := tests ++ [([(ku, Place.TL.usize, Expr.lit (.int .usize K)), (kv, Place.TL.nat, Expr.natBox (.of ku)), (g, Place.TL.bool, Expr.natCmp .le (.of kv) (.of x) false)], some g)]
    for (p, q, strict) in st.relations do
      let g ← fresh
      tests := tests ++ [([(g, Place.TL.bool, Expr.natCmp (if strict then .lt else .le) (.of p) (.of q) false)], some g)]
    for (gd, se) in guards do
      let mut args : List Operand := []
      let mut pre : List (Var × Place.TL × Expr) := []
      for q in se.params do
        if q.erased then let e ← fresh; pre := pre ++ [(e, Place.TL.erased, Expr.lit .erased)]; args := args ++ [.of e]
        else args := args ++ [.of gd.arr]
      let sz ← fresh
      pre := pre ++ [(sz, Place.TL.nat, Expr.prim gd.sizeFn args)]
      let g ← fresh
      if let .var x := gd.bound then
        early := early ++ [(pre ++ [(g, Place.TL.bool, Expr.natCmp .lt (.of x) (.of sz) true)], some g)]
      else
        let su ← fresh
        let (le, xe) ← evalSE small gd.bound
        tests := tests ++ [(pre ++ [(su, Place.TL.natWord .usize, Expr.natSmall .usize (.of sz))] ++ le ++ [(g, Place.TL.bool, Expr.arith .lt (.of xe) (.of su))], some g)]
    for e in ents do
      match e with
      | .lower p m =>
        let (o, g) := (← fresh, ← fresh)
        tests := tests ++ [([(o, Place.TL.nat, Expr.lit (.nat m)), (g, Place.TL.bool, Expr.natCmp .le (.of o) (.of d.formals[p]!.x) false)], some g)]
      | .rel p k j =>
        let (g1, u, f) := (← fresh, ← fresh, ← fresh)
        let jv := d.formals[j]!.x
        tests := tests ++ [([(g1, Place.TL.bool, Expr.natCmp .le (.of jv) (.of bv) true)], some g1), ([(f, .stated .natTy .obj, Expr.proj (.obj k) (.of d.formals[p]!.x)), (u, Place.TL.bool, Expr.natCmp .le (.of f) (.of jv) true)], some u)]
      | .le p j =>
        let (g1, g2) := (← fresh, ← fresh)
        let jv := d.formals[j]!.x
        tests := tests ++ [([(g1, Place.TL.bool, Expr.natCmp .le (.of jv) (.of bv) true)], some g1), ([(g2, Place.TL.bool, Expr.natCmp .le (.of d.formals[p]!.x) (.of jv) true)], some g2)]
      | .gseed p b =>
        let (cu, cv, g) := (← fresh, ← fresh, ← fresh)
        tests := tests ++ [([(cu, Place.TL.usize, Expr.lit (.int .usize b)), (cv, Place.TL.nat, Expr.natBox (.of cu)), (g, Place.TL.bool, Expr.natCmp .le (.of d.formals[p]!.x) (.of cv) true)], some g)]
      | .col .. | .gload .. => pure ()
    for p in colPs do
      let g ← fresh
      tests := tests ++ [([(g, Place.TL.bool, match Narrow.colMask d ents p with
        | some (el, m) => Expr.op (.arr (.small m) el) [.of d.formals[p]!.x] | none => Expr.lit (.bool false))], some g)]
    let r ← fresh
    let ps := d.formals.map (·.x)
    let fastCall : Code := .let r (d.ret.produced d.ret.lay) false (.call fd.name (ps.map .of)) (.ret (.of r))
    let body := (early ++ tests).foldr (init := fastCall) fun (ls, g) k =>
      Narrow.wrap ls (match g with | some g => .cases (.of g) [(0, .jmp slow []), (1, k)] none | none => k)
    let r2 ← fresh
    return Code.jp slow [] {} (.let r2 (d.ret.produced d.ret.lay) false (.call (slowName d.name) (ps.map .of)) (.ret (.of r2))) (.let bu (.usize) false (.lit (.int .usize B)) (.let bv (Place.TL.nat) false (.natBox (.of bu)) body)) : M Code).run' { next := st.next }
  let slowD := { d.mapFacts (fun _ f => { f with range := false }) with name := slowName d.name, body := renameSelf d.name (slowName d.name) d.body, made := (d.name, .slow) :: d.made }
  let guards := (steps.map fun s => s!"x_{s}==1") ++ (seed.map fun (x, b) => s!"x_{x}<={pow2 bits b}") ++ (lows.map fun (x, K) => s!"x_{x}>={K}") ++
    (st.relations.toList.map fun (p, q, strict) => s!"x_{p}{if strict then "<" else "<="}x_{q}") ++ (st.guards.toList.map fun g => s!"{g.bound.str}<size(x_{g.arr})") ++ (ents.filterMap fun
    | .lower p m => some s!"x_{d.formals[p]!.x}>={m}"
    | .rel p k j => some s!"field{k}(x_{d.formals[p]!.x})<=x_{d.formals[j]!.x}"
    | .le p j => some s!"x_{d.formals[p]!.x}<=x_{d.formals[j]!.x}"
    | .gseed p b => some s!"x_{d.formals[p]!.x}<={pow2 bits b} (again at each self call that does not prove it)"
    | .gload x b => some s!"loaded x_{x}<={pow2 bits b} (in the copy)"
    | .col .. => none) ++ colPs.map fun p =>
      s!"small-words(x_{d.formals[p]!.x}).{".".intercalate (ents.filterMap fun | .col q k => if q == p then some (toString k) else none | _ => none)}"
  let detail := s!"{if calls.isEmpty then "versioned-call" else "versioned"}\tbound={pow2 bits B}\tguards={", ".intercalate guards}\thoisted={st.hoisted}\tkept={base}->{k}\tir-nodes={d.body.nodeCount}->{d.body.nodeCount + fd.body.nodeCount + disp.nodeCount}"
  let clone := if st.guards.isEmpty && st.relations.isEmpty && lows.isEmpty && !plain then some (d.name, fd.name, seed.map (fun (x, b) => ((d.formals.findIdx? (·.x == x)).getD 0, b)), ents) else none
  let out : VersionOut := ([Check.prune { d with body := disp }, slowD, fd], [(fd.name, seed, lows)], detail, clone, [(fd.name, ents)])
  return (out, { kept := k, hoisted := st.hoisted, exits })

def versionDecl (bits : Nat) (leaves : HashMap Lean.Name Leaf) (callers : HashMap Lean.Name (List (Lean.Name × HashMap Var Expr × List Var))) (exts : HashMap Lean.Name ExtFn) (sums : Narrow.Sums) (modes : Bool) (d : Decl) (inPlace : Bool := true) (gw : Bool := true) (elems : List Nat := []) (quiet : Lean.Name → Bool := fun _ => false) : Except Reason VersionOut :=
  (Id.run ((versionDeclM bits leaves callers exts modes d inPlace gw elems).run.run' (Narrow.Memo.new { bits, sums, quiet }))).map Prod.fst

private def chooseVersion (d : Decl) (run : Decl → Except Reason (VersionOut × Cost))
    (alternative : Unit → Decl × List Decl) : Except Reason VersionOut := Id.run do
  let direct := run d
  let fallback := direct.map Prod.fst
  let cost ← match direct with
    | .ok (_, c) => pure c
    | .error (.noGain _ before _) => pure { kept := before, hoisted := 0, exits := 0 }
    | .error _ => return fallback
  if cost.kept == 0 && cost.exits == 0 then return fallback
  let (loop, wrappers) := alternative ()
  if wrappers.isEmpty then return fallback
  let .ok ((ds, rest), c) := run loop | return fallback
  return if c.improves cost then .ok (wrappers ++ ds, rest) else fallback

def program (bits : Nat) (modes : Bool) (p : Program) (exts : List ExtFn) (rangeElim := true) (cols := true) (inPlace := true) (gw := true) (facts : PassCache.Facts.Index := ({} : PassCache.Facts).index) : Except String (Program × List (Lean.Name × List (Var × Nat) × List (Var × Nat)) × List (Lean.Name × Lean.Name × List (Nat × Nat) × List Narrow.Entry) × List (Lean.Name × List Narrow.Entry) × Array Event) := do
  let (p, log) ← if rangeElim then Version.rangeElim p else pure (p, #[])
  let available := (p.addExtDefaults exts).extMap
  let sums := Narrow.summaries bits p cols
  let q := Extract.Quiet.of facts p
  let leaves : HashMap Lean.Name Leaf := p.decls.foldl (init := {}) fun m g =>
    if g.once || g.cinline then m else match h : leaf? g.body with
      | some (ls, r) => m.insert g.name ⟨(g.params.map (·.1), ls, r), leaf?_noCall h⟩
      | none => m
  let mut callers : HashMap Lean.Name (List (Lean.Name × HashMap Var Expr × List Var)) := {}
  let callees := p.callGraph
  for d in p.decls do
    let cs := d.body.calls
    unless cs.isEmpty do
      let ls := lets {} d.body
      for (h, xs) in cs do
        callers := callers.insert h ((d.name, ls, xs.map (·.var)) :: callers.getD h [])
  let na := if cols then Narrow.natArrays p else {}
  let roots := p.decls.flatMap fun d =>
    let cs := callees.getD d.name []
    if cs.contains d.name then cs.filter (· != d.name) else []
  let inner := Graph.reach callees roots
  let used := Thunk.mk fun _ => Hpl.Fresh.used p
  let mut decls := #[]
  let mut seeds := #[]
  let mut clones := #[]
  let mut entries := #[]
  let mut log := log
  for d in p.decls do
    if d.cinline then decls := decls.push d; continue
    let elems := if inner.contains d.name then [] else na.getD d.name []
    let run := fun loop => (versionDeclM bits leaves callers available modes loop inPlace gw elems).run.run'
      (Narrow.Memo.new { bits, sums, quiet := q.pure })
    let alternative := fun _ => if !d.keepsCode modes && (callees.getD d.name []).contains d.name then balance d used available else (d, [])
    match chooseVersion d run alternative with
    | .ok (ds, s, l, cl, en) =>
      for q in ds do decls := decls.push q
      for q in s do seeds := seeds.push q
      log := log.push (.versioned d.name l)
      if let some q := cl then clones := clones.push q
      for q in en do entries := entries.push q
    | .error why =>
      decls := decls.push d
      if !(selfTail d.name d.body).isEmpty then log := log.push (.kept d.name why)
  return ((p.withDecls decls.toList).addUsedExtDefaults exts, seeds.toList, clones.toList, entries.toList, log)

end Hpl.Version

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def version : Pass Unit Narrow.Seeds {} {} :=
  let ks : List Knob := [.version, .callpat, .range, .smallwords, .hoist, .gword, .unique]
  { name := "version"
    Params := VersionP
    params c _ := { index := c.facts.index, word := c.flags.word, vexts := c.pre.vexts, gates := gates ks c }
    enabled c := !c.flags.off .version
    finish := .snapS
    run := fun prm _ fused => do
      let ix := prm.index
      let off := prm.gates.off
      let fused ← if off .callpat then pure fused else CallPat.program (!off .unique) fused .late
      let (q, a) ← checkedAround fused
        (fun q => Version.program prm.word (!off .unique) q prm.vexts (rangeElim := !off .range) (cols := !off .smallwords) (inPlace := !off .hoist) (gw := !off .gword) (facts := ix))
        (fun r (sd, cl, en, lg) => (sd.map fun (n, x) => (r n, x), cl.map fun (n, m, x) => (r n, r m, x), en.map fun (n, x) => (r n, x), lg.map (·.rename r)))
      events (.version a.2.2.2)
      return (.out q, { seeds := a.1, clones := a.2.1, entries := a.2.2.1 }) }

end Hpl.Pipeline.Passes
