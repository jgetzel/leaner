module

public import Hpl.Pass.Linkage
public import Hpl.Pass.Lower
public import Hpl.Pass.PassM
public import Hpl.Pass.Unbox.Attempt
public import Hpl.Pass.Unbox.Facts
import Hpl.Pass.Unbox.Capture
import Hpl.Pass.Unbox.Conv
import Hpl.Pass.Unbox.Images
import Hpl.Pass.Unbox.Code
public import Hpl.Pass.Unbox.Hints
import Gear.Fix
import Gear.Graph
import Hpl.Front.CodeKit
import Hpl.Front.IR.Array
import Hpl.Front.Rep
public import Hpl.Pass.Unbox.Analysis
import Hpl.Front.Fresh
public import Hpl.Pass.Realize
open Gear

public section

namespace Hpl.Unbox

open Std

def allPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | a :: as, b :: bs => f a b && allPairs f as bs
  | [], [] => true
  | _, _ => false

private structure FlatShape where
  params : List Ty
  result : Ty
  deriving Hashable

private instance : BEq FlatShape :=
  ⟨fun a b => a.result.sameStorage b.result && allPairs Ty.sameStorage a.params b.params⟩

private structure FlatChoices where
  sigs : HashMap FlatShape Nat := {}
  added : List FlatSig := []
  nextSig : Nat := 0
  nextVar : Nat := 0

private def FlatChoices.intern (s : FlatChoices) (key : FlatShape) : Nat × FlatChoices :=
  match s.sigs[key]? with
  | some i => (i, s)
  | none =>
    let i := s.nextSig
    (i, { s with sigs := s.sigs.insert key i, added := ⟨i, key.params, key.result⟩ :: s.added, nextSig := i + 1 })

private def flatReturn (x : Var) (t : Place.TL) (k : Code) : Option (Place.TL × (Var → Code)) := do
  let (y, u, tail) := match k with
    | .let y u false (.conv c z) tail =>
      if c.kind u.key == Conv.Kind.unbox && z.var == x && z.cast.isNone then (y, u.produced u.lay, tail) else (x, t, k)
    | _ => catchall% (x, t, k)
  match tail with
  | .jmp j [a] =>
    guard (a.var == y && a.cast.isNone)
    return (u, fun r => .jmp j [.of r])
  | .ret a =>
    guard (a.var == y && a.cast.isNone)
    return (u, fun r => .ret (.of r))
  | _ => catchall% none

private def flatAlternative (adts : HashMap Ty.Key AdtInfo) (available : HashSet FlatShape)
    (primary : FlatShape) (c : Operand) (pre : Code) : Option (FlatShape × (Nat → Var → Code)) := do
  let mut boxes : HashMap Var (Ty × Operand) := {}
  let mut k := pre
  for _ in [0:primary.params.length] do
    let .let x u false (.conv c y) rest := k | break
    unless c.kind u.key == Conv.Kind.box do break
    let t := c.held
    guard (y.cast.isNone && !boxes.contains y.var && !boxes.contains x)
    boxes := boxes.insert x (t, y)
    k := rest
  let .let x t false (.ap a args) tail := k | none
  guard (a == c && a.cast.isNone && args.length == primary.params.length)
  guard (boxes.all fun z _ => args.countP (·.var == z) == 1)
  let (u, done) ← flatReturn x t tail
  guard (u.lay.sameStorage primary.result)
  let ys ← (args.zip primary.params).mapM fun (y, want) => do
    guard y.cast.isNone
    let arg := boxes.getD y.var (.obj, y)
    guard (arg.1.sameStorage want || arg.1.sameStorage ((leanWant adts want).getD .obj))
    return arg
  let key : FlatShape := ⟨ys.map (·.1), u.lay⟩
  guard (key != primary && available.contains key)
  return (key, fun i r => .let r u false (.op (.clo (.call ⟨i, key.params, key.result⟩)) (c :: ys.map (·.2))) (done r))

private def addFlatAlternative (adts : HashMap Ty.Key AdtInfo) (available : HashSet FlatShape)
    (primary : FlatShape) (c : Operand) (slow : Code) : StateM FlatChoices Code := do
  match slow with
  | .let x t false (.op (.clo (.test tg k)) [a]) (.cases z [(0, rest), (1, yes)] none) =>
    if a == c && a.cast.isNone && x == z.var && z.cast.isNone then
      let no ← addFlatAlternative adts available primary c rest
      return .let x t false (.op (.clo (.test tg k)) [a]) (.cases z [(0, no), (1, yes)] none)
  | _ => catchall% pure ()
  let some (key, fast) := flatAlternative adts available primary c slow | return slow
  let (i, s) := (← get).intern key
  let z := s.nextVar
  set { s with nextVar := z + 2 }
  return .let z .bool false (.op (.clo (.test (.sig ⟨i, key.params, key.result⟩) 0)) [c])
    (.cases (.of z) [(0, slow), (1, fast i (z + 1))] none)

def flatAlternatives (p : Program) : Program := Id.run do
  let adts := p.adtMap
  let mut choices : FlatChoices := {}
  let mut tests : HashMap Nat FlatShape := {}
  for s in p.flats do
    choices := { choices with nextSig := max choices.nextSig (s.idx + 1), sigs := choices.sigs.insert ⟨s.params, s.ret⟩ s.idx }
    if s.params.any (deepTy adts) then tests := tests.insert s.idx ⟨s.params, s.ret⟩
  if tests.isEmpty then return p
  let available : HashSet FlatShape := p.decls.foldl (init := {}) fun s d =>
    if d.flatOf?.isSome && !d.hasAssumptions then
      s.insert ⟨(d.params.drop 1).map (·.2.lay), d.ret.lay⟩ else s
  if available.isEmpty then return p
  let mut decls := #[]
  for d in p.decls do
    unless d.body.any (fun | .let _ _ _ (.op (.clo (.test (.sig s) _)) _) _ => tests.contains s.idx | _ => catchall% false) do
      decls := decls.push d
      continue
    let hooks : Code.Hooks (StateM FlatChoices) Unit := {
      «let» := fun _ x t ct e _ k => do
        let k ← k
        if let (.op (.clo (.test (.sig s) _)) [c], .cases z [(0, slow), (1, fast)] none) := (e, k) then
          if let some primary := tests[s.idx]? then
            if !ct && z.var == x && z.cast.isNone && c.cast.isNone then
              let slow ← addFlatAlternative adts available primary c slow
              return .let x t ct e (.cases z [(0, slow), (1, fast)] none)
        return .let x t ct e k }
    let (body, s) := (Code.rewriteM hooks.toRewrite () d.body).run { choices with nextVar := d.firstVar }
    choices := s
    decls := decls.push { d with body }
  return { p.withDecls decls.toList with flats := choices.added ++ p.flats }

def unboxedRemarks (word : Nat) (table : Lower.Table) (p q : Program) : List Remark :=
  if p.unboxed.isEmpty then [] else
  let held := Ty.heldStructs p.adtMap
  let clone (m : Made) : Bool := m matches .refined | .mapLoop | .refCell _
  let base (d : Decl) : Lean.Name :=
    let path := d.made.takeWhile fun (_, m) => clone m || (m matches .hpl | .slow | .fast | .unpacked)
    (path.getLast?.map (·.1)).getD d.name
  let isClone (d : Decl) := d.made.any (clone ·.2)
  let clonedSet : HashSet Lean.Name := q.decls.foldl (fun s d => if isClone d then s.insert (base d) else s) {}
  let roots := q.decls.filterMap fun d => if isClone d || !clonedSet.contains (base d) then some d.name else none
  let names : HashSet Lean.Name := q.decls.foldl (·.insert ·.name) {}
  let live := Graph.reach (q.decls.foldl (fun g d => g.insert d.name ((callsStoppingAtRc d.body).filter names.contains)) ({} : Graph Lean.Name)) roots
  let rctx := Realize.ctxOf word q
  q.decls.flatMap fun d =>
    if d.computedOnce || q.decls.any (·.madeAs .hpl == some d.name) || !live.contains d.name || p.generated.contains (base d) then [] else
      (leanCells held p.unboxed (p.cstructs.map (·.key)) (table.leanCellOf? held p.unboxed) d.params (Realize.seenBody rctx d)).map fun (x, reason) => { decl := d.name, site := x, reason }

def slotForeign? (adts : Std.HashMap Ty.Key AdtInfo) (shaped : HashSet Ty.Key) (root : Ty) : Option Ty := Id.run do
  let mut seen : HashSet Ty := {}
  let mut todo := [root]
  while let t :: ts := todo do
    todo := ts
    if seen.contains t then continue
    seen := seen.insert t
    match t with
    | .obj | .int | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => pure ()
    | .arr e =>
      if !e.keptInSlot then return some t
      todo := e :: todo
    | .adt k | .sum k =>
      let objOnly := t matches .adt _
      if objOnly && !shaped.contains k then return some t
      if let some a := adts[k]? then
        todo := (a.ctors.flatMap fun c => c.fields.filterMap fun (s, f) =>
          if objOnly && !(s matches .obj _) then none else some f) ++ todo
    | .struct _ r =>
      match t.fixed? with
      | some (_, e) => todo := e :: todo
      | none => todo := r.fields.map (·.2) ++ todo
  return none

inductive ForeignIssue where
  | unknown (part : Ty.Lean)
  | growing (head : Lean.Name)
  | layout (part : Ty.Lean) (held : Ty)

structure ForeignEdge where
  decl : Lean.Name
  site : Var
  what : String
  key : Ty.Lean
  issue : ForeignIssue

def ForeignEdge.text (e : ForeignEdge) : String :=
  match e.issue with
  | .unknown part => s!"{e.what}: cannot determine the layout of foreign slot `{part}` in `{e.key}`"
  | .growing h => s!"{e.what}: recursive foreign boundary type `{h}` nests its own arguments without bound"
  | .layout part held =>
    let inside := if part == e.key then "" else s!" inside the `{e.key.render}`"
    s!"{e.what}: the `{part.render}`{inside} is in hpl's layout, where `{held.show}` differs from Lean's, but C outside Lean's runtime reads it in Lean's layout"

def foreignEdges (table : Lower.Table) (fromC : Lean.Name → Bool) (p : Program) : List ForeignEdge :=
  let adts := p.adtMap
  let shaped := Ty.leanShaped adts
  let exts := p.extMap
  let cx := Images.Foreign.of p.datas
  let issue? (slot : Bool) (k : Ty.Lean) : Option ForeignIssue :=
    match cx.slots slot k with
    | .error h => some (.growing h)
    | .ok ks => ks.findSome? fun u =>
      if u.opaqueKey || u.isParam then some (.unknown u)
      else match table.canon u with
        | none => some (.unknown u)
        | some t => (slotForeign? adts shaped t).map (.layout u)
  p.decls.flatMap fun d =>
    let tls := d.tlMap
    let edge (x : Var) (what : String) (slot : Bool) (key : Ty.Lean) : List ForeignEdge :=
      ((issue? slot key).map fun issue => { decl := d.name, site := x, what, key, issue }).toList
    let external (f : Lean.Name) (ys : List Operand) (x : Var) (result : Ty.Lean) (arity : Option Nat) : List ForeignEdge := Id.run do
      let some e := exts[f]? | return []
      unless e.foreign do return []
      let (ps, r) := e.keys.getD (List.replicate e.params.length .anyTy, .anyTy)
      let pap := arity.isSome
      let ps := applicationParams arity e.voids ps (.const ``lcVoid)
      let params := applicationParams arity e.voids (e.params.map some) none
      let actual := ys.map fun y => (tls[y.var]?).map (·.key)
      let ret := Ty.Lean.arrows (ps.drop ys.length) r
      let subst := (Ty.Lean.substitution? (ps.take ys.length) ret actual (some result) true).getD []
      let check (v : Var) (what : String) (slot : Bool) (k : Ty.Lean) (a : Option Ty.Lean) :=
        let slot := slot || k.isParam || k.opaqueKey
        let declared := (k.inst subst).eraseVars
        let bound := (a.getD .anyTy).eraseVars
        match declared.mergeEvidence? bound with
        | some key => edge v what slot key
        | none => edge v what slot declared ++ edge v what slot bound
      let args := (ys.zip params).zipIdx.flatMap fun ((y, q), i) =>
        match q with
        | none => []
        | some q => if q.erased then [] else check y.var s!"argument {i} of `{f}`" (pap || q.poly) (ps[i]?.getD .anyTy) (actual[i]?).join
      let what := if pap then s!"a closure of `{f}`" else s!"the result of `{f}`"
      return args ++ check x what (pap || e.rpoly) ret (some result)
    let fromC := if !(fromC d.name || d.made.any (·.2 matches .ffi)) then [] else
      d.params.flatMap (fun (x, tl) => edge x s!"parameter x_{x} of `{d.name}`, which C calls" false tl.key) ++
        (Code.rets d.body).head?.toList.flatMap fun x => edge x s!"the result of `{d.name}`, which C calls" false d.ret.key
    fromC ++ d.body.collect fun
      | .let x tl _ (.prim f ys) _ => external f ys x tl.key none
      | .let x tl _ (.pap f _ n ys) _ => external f ys x tl.key (some n)
      | _ => catchall% []

private abbrev RefNode := Rep.KeyNode

private structure RefFlow where
  inputs : Graph RefNode := {}
  reads : Rep.Evidence RefNode := {}

private def RefFlow.connect (s : RefFlow) (dst src : RefNode) : RefFlow :=
  { s with inputs := s.inputs.insert dst (src :: s.inputs.getD dst []) }

private def refAlias? : Expr → Option Operand
  | .var a => some a
  | .conv c a => if c.src == .obj && c.dst == .obj && c.mode == .copy then some a else none
  | _ => catchall% none

private def RefFlow.collect (decls : HashMap Lean.Name Decl) (s : RefFlow) (d : Decl) : RefFlow :=
  let node (x : Var) : RefNode := (d.name, some x)
  let result (g : Lean.Name) : RefNode := (g, none)
  let forward (s : RefFlow) (g : Lean.Name) (pairs : List ((Var × Place.TL) × Operand)) :=
    pairs.foldl (fun s ((x, t), a) =>
      if t.lay == .obj && a.cast.isNone then s.connect (g, some x) (node a.var) else s) s
  let bind (s : RefFlow) (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) : RefFlow := Id.run do
    match e with
    | .call g args =>
      let some callee := decls[g]? | return s
      let s := if ct || t.lay != .obj then s else s.connect (node x) (result g)
      return forward s g (callee.params.zip args)
    | .pap g _ n args =>
      let some callee := decls[g]? | return s
      if n == callee.params.length then return forward s g (callee.params.zip args)
      unless n == callee.params.length + callee.voids.length do return s
      let slots := voidSlots callee.voids n callee.params
      let captured := (slots.zip args).filterMap fun (p, a) => p.map (·, a)
      return forward s g captured
    | .prim g args =>
      unless (Prim.refOp? g matches some .get | some .take | some .swap) && t.key.elem?.isSome do return s
      let some r := (Prim.arg? g .ref).bind (args[·]?) | return s
      return { s with reads := s.reads.note (node r.var) t.key }
    | _ => catchall% do
      let some y := refAlias? e | return s
      return if !ct && y.cast.isNone then s.connect (node x) (node y.var) else s
  Code.walk (ρ := HashMap JoinId (List (Var × Place.TL))) (γ := RefFlow → RefFlow) (fun joins _ fc s =>
    match fc with
    | .let x t ct e k => k joins (bind s x t ct e)
    | .jp j ps _ b k =>
      let inner := joins.insert j ps
      k inner (b inner s)
    | .jmp j args => forward s d.name ((joins.getD j []).zip args)
    | .ret y => if y.cast.isNone then s.connect (result d.name) (node y.var) else s
    | .cases _ alts df =>
      let s := alts.foldl (fun s a => a.2 joins s) s
      match df with
      | some k => k joins s
      | none => s
    | .inc _ _ k | .dec _ k => k joins s
    | .unreachable => s) {} d.body s

private def RefFlow.solve (s : RefFlow) : Rep.Evidence RefNode := Id.run do
  let live := s.inputs.reach s.reads.keys
  let g := live.fold (fun (g : Graph RefNode) x => g.insert x (s.inputs.getD x [])) {}
  let merge (a b : Option Ty.Lean) := do (← a).mergeEvidence? (← b)
  let mut facts : Array (Option Ty.Lean) := #[]
  let mut out : Rep.Evidence RefNode := {}
  for (comp, preds) in g.condense [] do
    let incoming := preds.foldl (fun k i => merge k (facts[i]?.join)) (some .anyTy)
    let key := comp.foldl (fun k x => merge k (s.reads.getD x (some .anyTy))) incoming
    facts := facts.push key
    for x in comp do out := out.insert x key
  return out

private structure RefWrite where
  ref : Var
  index : Nat
  value : Operand
  source : Ty.Lean

private def arrayWrites (exts : HashMap Lean.Name ExtFn) (d : Decl) : HashMap Var RefWrite := Id.run do
  let mut sources : HashMap Var Ty.Lean := {}
  let mut writes : HashMap Var RefWrite := {}
  for c in d.body.nodes do
    let .let x t ct e _ := c | continue
    if let some a := refAlias? e then
      if let some k := sources[a.var]? then
        if !ct && a.cast.isNone then sources := sources.insert x k
    let .prim g args := e | continue
    if t.lay == .obj && t.want.isNone && t.key.anyHead && (exts[g]?.bind (·.aop?)).any (·.arrayArg.isNone) then
      sources := sources.insert x t.key
    let some op := Prim.refOp? g | continue
    let some i := Prim.arg? g .val | continue
    let some a := args[i]? | continue
    let some src := sources[a.var]? | continue
    let some r := if op == .mk then some x else ((Prim.arg? g .ref).bind (args[·]?)).map (·.var) | continue
    writes := writes.insert x ⟨r, i, a, src⟩
  return writes

private def refArrays (table : Lower.Table) (p : Program) : Except Error Program := do
  unless p.exts.any (fun e => (Prim.refOp? e.name).isSome) do return p
  let exts := p.extMap
  let writes := p.decls.foldl (fun (m : HashMap Lean.Name (HashMap Var RefWrite)) d =>
    let ws := arrayWrites exts d
    if ws.isEmpty then m else m.insert d.name ws) {}
  if writes.isEmpty then return p
  let flow := p.decls.foldl (RefFlow.collect p.declMap) {}
  let evidence := flow.solve
  p.mapDeclsM fun d => do
    let some ws := writes[d.name]? | return d
    let mut stores : HashMap Var (RefWrite × Ty.Lean × Ty) := {}
    for (x, w) in ws do
      let some observed := evidence[(d.name, some w.ref)]? | continue
      let some key := observed.bind (w.source.mergeEvidence? ·)
        | throw (.other s!"unbox: inconsistent array payloads for reference x_{w.ref} in `{d.name}`")
      let some lay@(.arr _) := table.canon key | continue
      stores := stores.insert x (w, key, lay)
    if stores.isEmpty then return d
    let base := d.firstVar
    let body := d.body.map { bind := fun x t ct e k =>
      match stores[x]? with
      | none => .let x t ct e k
      | some (w, key, lay) =>
        let y := base + x
        .let y (.stated key lay) false (.conv { src := .obj, dst := lay } w.value)
          (.let x t ct (e.mapOpsIdx fun j v => if j == w.index then .of y else v) k) }
    return { d with body }

private def rebuilds (layouts : HashMap Var Ty) (body : Code) : Bool :=
  Code.walk (ρ := List (Ty × Nat)) (fun available _ fc => match fc with
    | .let x _ _ (.ctor tag n u b _) k =>
      match layouts[x]? with
      | some t@(.adt _) =>
        if n + u + b == 0 then k available
        else available.contains (t, tag) && k (available.erase (t, tag))
      | _ => k available
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k available
    | .cases x alts d =>
      let arm (tag : Nat) := match layouts[x.var]? with
        | some t@(.adt _) => (t, tag) :: available
        | _ => available
      alts.all (fun (tag, a) => a (arm tag)) && d.all (· available)
    | .jp _ _ _ b k => b available && k available
    | .jmp .. | .ret .. | .unreachable => true) [] body

section

local instance : BEq Ty := ⟨Ty.sameStorage⟩

private def spineField? (table : Lower.Table) (t : Ty) (tag : Option Nat) (slot : Slot) : Option Ty := do
  match t with
  | .struct _ r => (r.fields.lookup slot).filter (· matches .adt (.lean _) | .arr (.adt (.lean _)) | .struct (.cell _) _)
  | .adt (.lean k) =>
    guard (table.data.keyAt k tag slot == some k)
    return t
  | _ => catchall% none

private def spinePrim (exts : HashMap Lean.Name ExtFn) (defs : HashMap Var Expr) (get : Operand → Option Ty)
    (out : Option Ty) (f : Lean.Name) (xs : List Operand) : Bool := Id.run do
  if out.isNone && xs.all (fun a => (get a).isNone) then return true
  let some ext := exts[f]? | return false
  let args := (xs.zip ext.params).filter (!·.2.erased) |>.map (·.1)
  unless allPairs (fun a p => (get a).isNone || (a.cast.isNone && !p.erased)) xs ext.params do return false
  match ext.standardOp? with
  | some (.markLinear .arr) | some (.propagateMark .arr) =>
    return (out matches some (.arr _)) && args.all (fun a => get a == out)
  | _ =>
    let some op := ext.aop? | return false
    let array := match op.arrayArg with
      | some j => args[j]? >>= get
      | none => out
    let some (.arr e) := array | return false
    if op matches .get! | .getBor! then
      unless args.head?.any (fun v => (defs[v.var]?.bind Placeholder.of?).isSome) do return false
    unless e.elemPlace.supports op do return false
    let changed (t : Ty) := if t == .arr e || t == e then some t else none
    let fits (a : Operand) (t : Ty) := get a == changed t ||
      (t == e && (get a).isNone && a.cast.isNone && (defs[a.var]?.bind Placeholder.of?).isSome)
    return out == changed (op.resAt e (.arr e)) && allPairs fits args (op.argTys e)

private def spineConstant? (cells : HashMap Ty.Lean AdtInfo) (change : Place.TL → Option Ty) (d : Decl) : Option Ty := do
  guard (d.computedOnce && d.formals.isEmpty)
  let b ← d.baked
  let t@(.arr (.adt (.lean k))) ← change d.ret | none
  let a ← cells[k]?
  let .obj i := b.root | none
  let .arr xs ← b.objs[i]? | none
  guard (xs.all fun
    | .box tag => a.ctors.any (fun r => r.cidx == tag && r.fields.isEmpty)
    | .obj _ => false)
  return t

private def spineCalls? (table : Lower.Table) (exts : HashMap Lean.Name ExtFn) (change : Place.TL → Option Ty)
    (constants : HashMap Lean.Name Ty) (candidates : HashMap Lean.Name Decl) (d : Decl) : Option (List Lean.Name) := do
  let layouts := d.slotMap change
  guard (!d.noAlloc || rebuilds layouts d.body)
  let get (x : Operand) := layouts[x.var]?
  let plain (a : Operand) := a.cast.isNone || !layouts.contains a.var
  let result := change d.ret
  let builder := match result with
    | some (.struct _ r) =>
      match r.fields.filterMap fun (_, t) => if t matches .adt _ then some t else none with
      | [t] => some t
      | _ => none
    | _ => result
  let defs := d.body.defs
  let joins := d.body.joins
  let mut calls := []
  for c in d.body.nodes do
    match c with
    | .ret x => guard (plain x && get x == result)
    | .jmp j xs => guard (xs.all plain && xs.map get == (← joins.lookup j).map (change ·.2))
    | .cases x .. => guard (plain x)
    | .let x _ _ e _ =>
      let out := layouts[x]?
      guard (e.ops.all plain)
      match e with
      | .call g xs =>
        if xs.isEmpty && out.isSome && constants[g]? == out then continue
        match candidates[g]? with
        | some gd =>
          guard (gd.formals.map (change ·.tl) == xs.map get && change gd.ret == out)
          guard (change gd.ret == result || (gd.formals.zip xs).all fun (q, a) =>
            !(q.tl.lay matches .struct .lb _) || (defs[a.var]? matches some (.op (.lb .new) [])))
          calls := g :: calls
        | none => guard (out.isNone && xs.all (fun y => (get y).isNone))
      | .prim f xs => guard (spinePrim exts defs get out f xs)
      | .op (.lb .hole) [] => pure ()
      | .op (.lb .fin) [_, v] => guard (out == get v && out == builder)
      | .op (.lb .link) [_, v, _] => guard (get v == builder)
      | .var y => guard (out == get y)
      | .ctor tag _ _ _ fs =>
        guard (fs.all fun (s, y) => out.bind (spineField? table · (some tag) s) == get y)
      | .proj s y => guard (out == (get y).bind (spineField? table · none s))
      | _ => catchall% guard (out.isNone && !e.vars.any layouts.contains)
    | .jp .. | .inc .. | .dec .. | .unreachable => pure ()
  return calls

private structure SpineSites where
  layouts : HashMap Var (Ty × Lean.Name) := {}
  calls : HashMap Var Lean.Name := {}
  pairs : List (Lean.Name × Lean.Name) := []

private def spineSites (table : Lower.Table) (exts : HashMap Lean.Name ExtFn) (change : Place.TL → Option Ty) (targets : HashSet Lean.Name)
    (constants : HashMap Lean.Name Ty) (decls : HashMap Lean.Name Decl) (d : Decl) : SpineSites := Id.run do
  let layouts := d.slotMap change
  let get (x : Operand) := layouts[x.var]?
  let defs := d.body.defs
  let fits (q : Decl.Param) (a : Operand) :=
    let t := change q.tl
    let empty := (t matches some (.adt _)) && (defs[a.var]? matches some (.ctor _ 0 0 0 []))
    a.cast.isNone && (get a == t || empty) &&
      (!(q.tl.lay matches .struct .lb _) || (defs[a.var]? matches some (.op (.lb .new) [])))
  let mut classes : LayoutClasses := {}
  let mut blocked := d.formals.map (·.x)
  let mut calls := []
  for c in d.body.nodes do
    match c with
    | .ret x => blocked := x.var :: blocked
    | .jmp _ xs => blocked := xs.map (·.var) ++ blocked
    | .jp _ ps _ _ _ => blocked := ps.map (·.1) ++ blocked
    | .let x _ _ e _ =>
      let out := layouts[x]?
      match e with
      | .call g xs =>
        if xs.isEmpty && out.isSome && constants[g]? == out then continue
        if targets.contains g then
          if let some gd := decls[g]? then
            if change gd.ret == out && allPairs fits gd.formals xs then
              calls := (x, g) :: calls
              for y in xs do
                if layouts.contains y.var then classes := classes.link x y.var
              continue
      | .proj s y =>
        if y.cast.isNone && out == (get y).bind (spineField? table · none s) then
          if out.isSome then classes := classes.link x y.var
          continue
      | .ctor tag _ _ _ fs =>
        if fs.all (fun (s, y) => y.cast.isNone && out.bind (spineField? table · (some tag) s) == get y) then
          for (_, y) in fs do
            if layouts.contains y.var then classes := classes.link x y.var
          continue
      | .prim f xs =>
        if spinePrim exts defs get out f xs then
          for y in xs do
            if layouts.contains y.var then classes := classes.link x y.var
          continue
      | .var y =>
        if y.cast.isNone && get y == out && out.isSome then
          classes := classes.link x y.var
          continue
      | _ => catchall% pure ()
      if out.isSome then blocked := x :: blocked
      blocked := e.vars.filter layouts.contains ++ blocked
    | .cases x .. => if x.cast.isSome then blocked := x.var :: blocked
    | .inc .. | .dec .. | .unreachable => pure ()
  let bad := HashSet.ofList ((blocked.filter layouts.contains).map classes.root)
  let mut plan : SpineSites := {}
  let mut groups : HashMap Var Lean.Name := {}
  for (x, g) in calls do
    let root := classes.root x
    if bad.contains root then continue
    if let some h := groups[root]? then plan := { plan with pairs := (g, h) :: plan.pairs }
    groups := groups.insert root g
    plan := { plan with calls := plan.calls.insert x g }
  let layouts := layouts.fold (init := ({} : HashMap Var (Ty × Lean.Name))) fun m x t =>
    if let some g := groups[classes.root x]? then m.insert x (t, g) else m
  return { plan with layouts }

end

private def changedPayloads (table : Lower.Table) (d : Decl) : HashSet Ty.Lean :=
  let defs := d.body.defs
  let fresh (v : Operand) := match defs[v.var]? with
    | some (.ctor ..) | some (.call ..) | some (.prim ..) => true
    | some (.conv cv _) => cv.layKind == .box
    | _ => catchall% false
  d.body.fold (fun keys node => match node with
    | .let _ t _ (.ctor c _ _ _ fs) _ =>
      if fs.any (fun (s, v) => fresh v && table.data.paramAt t.key (some c) s) then keys.insert t.key else keys
    | _ => catchall% keys) {}

private def inlineSpines (table : Lower.Table) (visible : Lean.Name → Bool) (p : Program) : Program × HashSet Lean.Name := Id.run do
  let calls := p.callGraph
  let recursive := calls.cycles []
  let mut cells : HashMap Ty.Lean AdtInfo := {}
  let mut starts := []
  for d in p.decls do
    unless recursive.contains d.name || d.noAlloc do continue
    let changed := changedPayloads table d
    for q in d.formals do
      if d.noAlloc && !q.mode.any (fun m => m.unique && !m.spine.isEmpty) then continue
      let k := q.tl.key
      if q.tl.lay != .obj || p.adtMap.contains (.lean k) || !changed.contains k then continue
      let some a := cells[k]? <|> table.inlineSpine? k | continue
      if !d.noAlloc && k != d.ret.key && !rebuilds (d.slotMap fun t => if k == t.key then some (.adt a.name) else none) d.body then continue
      cells := cells.insert k a
      starts := d.name :: starts
  if cells.isEmpty then return (p, {})
  let remember (m : HashMap (Ty.Lean × Ty) (Option Ty)) (tl : Place.TL) :=
    match tl.want with
    | some t@(.struct ..) =>
      let key := (tl.key, t)
      if m.contains key then m else m.insert key (table.inlineLayout? cells.contains tl.key t)
    | _ => m
  let records := p.decls.foldl (fun m d => d.formals.foldl (fun m q => remember m q.tl) (remember m d.ret)) {}
  let change (tl : Place.TL) : Option Ty := do
    guard (tl.lay == .obj)
    let ty := tl.want.getD .obj
    if let .struct .. := ty then
      if let some result := records[(tl.key, ty)]? then return ← result
    table.inlineLayout? cells.contains tl.key ty
  let constants := p.decls.foldl (init := ({} : HashMap Lean.Name Ty)) fun m d =>
    match spineConstant? cells change d with
    | some t => m.insert d.name t
    | none => m
  let candidates := p.decls.filter fun d =>
    !Lower.abiFixed d && !p.callbacks.any (·.fn == d.name) && !d.entry && !d.computedOnce && d.flatOf?.isNone && d.cloOf?.isNone &&
    d.formals.any (fun q => (change q.tl).isSome)
  let eligible := candidates.foldl (fun m d => m.insert d.name d) ({} : HashMap Lean.Name Decl)
  let graph := candidates.foldl (init := ({} : Graph Lean.Name)) fun graph d =>
    match spineCalls? table p.extMap change constants eligible d with
    | some calls => graph.insert d.name calls
    | none => graph
  let allowed := graph.greatestClosed
  if !starts.any allowed.contains then return (p, {})
  let connect (g : Graph Lean.Name) (x y : Lean.Name) :=
    (g.insert x (y :: g.getD x [])).insert y (x :: g.getD y [])
  let mut neighbors := graph.fold (init := ({} : Graph Lean.Name)) fun g n calls =>
    if allowed.contains n then calls.foldl (connect · n ·) g else g
  let mut plans : HashMap Lean.Name SpineSites := {}
  let closures := p.closureTargets
  let noAlloc := candidates.filterMap fun d => if d.noAlloc && allowed.contains d.name then some d.name else none
  let required := graph.reachBack noAlloc
  let mut entries : HashSet Lean.Name := {}
  let mut requested := required.toList
  for d in p.decls do
    if allowed.contains d.name || !(calls.getD d.name []).any allowed.contains then continue
    let plan := spineSites table p.extMap change allowed constants eligible d
    plans := plans.insert d.name plan
    requested := plan.calls.values ++ requested
    for (g, h) in plan.pairs do neighbors := connect neighbors g h
    for node in d.body.nodes do
      if let .let x _ _ (.call g _) _ := node then
        if allowed.contains g && !plan.calls.contains x then entries := entries.insert g
  let mut needSlots := closures
  let array (tl : Place.TL) := (change tl).any Ty.hasArr
  for d in candidates do
    unless allowed.contains d.name && (visible d.name || entries.contains d.name) do continue
    if !required.contains d.name || (d.noAlloc && entries.contains d.name) || array d.ret || d.formals.any (array ·.tl) then
      needSlots := needSlots.insert d.name
  let excluded := neighbors.reach (needSlots.toList.filter fun n => allowed.contains n && required.contains n)
  let region := neighbors.reach (starts.filter allowed.contains) excluded.contains
  let targets := graph.reach requested (!region.contains ·)
  if targets.isEmpty then return (p, {})
  let slots := graph.reach (needSlots.toList ++ region.toList.filter (!targets.contains ·)) (!region.contains ·)
  let mut workers : HashMap Lean.Name Lean.Name := {}
  let mut boxed : HashMap Lean.Name Lean.Name := {}
  let mut used := Fresh.used p
  for d in candidates do
    unless targets.contains d.name do continue
    if slots.contains d.name && !visible d.name && !closures.contains d.name then
      let (w, next) := Gear.Fresh.take used (.str d.name "_hpl_slots")
      boxed := boxed.insert d.name w
      used := next
    else if visible d.name || entries.contains d.name || slots.contains d.name then
      let (w, next) := Gear.Fresh.take used (if slots.contains d.name then .str d.name "_hpl_packed" else Made.hpl.name d.name)
      workers := workers.insert d.name w
      used := next
  let placed (d : Decl) (layouts : HashMap Var Ty) (packed : Var → Bool) :=
    let w := d.mapTL fun x t => if layouts.contains x then t.setHint layouts[x]? else t
    { w with shapes := w.shapes.filter (!layouts.contains ·.1),
             body := retarget (fun x g => if packed x then workers.getD g g else boxed.getD g g) w.body }
  let renamed (d : Decl) (name : Option Lean.Name) (tag : String) := match name with
    | some n => { d with name := n, internal := true, made := (d.name, .other tag) :: d.made }
    | none => d
  let mut active : HashSet Ty.Key := {}
  let mut decls := #[]
  let mut wrappers : HashSet Lean.Name := {}
  for d in p.decls do
    unless targets.contains d.name do
      if let some plan := plans[d.name]? then
        let layouts := plan.layouts.fold (init := ({} : HashMap Var Ty)) fun m x (t, g) =>
          if targets.contains g then m.insert x t else m
        decls := decls.push (placed d layouts fun x => (plan.calls[x]?).any targets.contains)
      else if region.contains d.name then
        decls := decls.push { d with body := retarget (fun _ g => boxed.getD g g) d.body }
      else decls := decls.push d
      continue
    let layouts := d.slotMap change
    let ret := change d.ret
    for t in layouts.values ++ ret.toList do
      active := t.fold {} { arr := true, adt := false, sum := false } (fun s u =>
        if let .adt k := u then s.insert k else s) active
    let w := placed d layouts (fun _ => true)
    let w := { w with formals := w.formals.map fun q =>
      if q.tl.lay != .obj || q.tl.want.isSome then q else
      match (table.canon q.tl.key).filter Ty.isScalar with
      | some t => { q with tl := q.tl.setHint (some t) }
      | none => q }
    let w := if ret.isSome then { w with ret := w.ret.setHint ret } else w
    if slots.contains d.name then
      let b := { d with body := retarget (fun _ g => boxed.getD g g) d.body }
      let b := renamed b boxed[d.name]? "_hpl_slots"
      let w := renamed w workers[d.name]? "_hpl_packed"
      decls := (decls.push w).push b
    else
      match workers[d.name]? with
      | none => decls := decls.push w
      | some name =>
        wrappers := wrappers.insert d.name
        decls := decls ++ (Images.forward d.clearWants w name).toArray
  let adts := (cells.values.filter (active.contains ·.name)).mergeSort fun a b => a.name.render ≤ b.name.render
  return ((p.withDecls decls.toList).withAdts (adts ++ p.adts), wrappers)

def lowerOnce (p : Program) (word : Nat) (table : Lower.Table) (leanVisible : Lean.Name → Bool) (flat strictLayout : Bool) : Except Error (Program × List Remark) := do
  let p := Images.adaptClosures table p
  let (p, wrappers) := inlineSpines table leanVisible p
  let p := p.withDecls (p.decls.map fun d => if d.computedOnce then { d with ret := d.ret.annotate .absent } else d)
  let (q, notes) ← attempt (← refArrays table p) word leanVisible (flat := flat) (want := fun k => (table.canon k).filter Lower.byValue)
  let lost := notes.filter (·.reason matches .conv _ (.body true))
  if strictLayout && !lost.isEmpty then throw (.lost lost)
  let q' ← finish (if flat then flatAlternatives q else q)
  let q' ← Images.lower table leanVisible q'
  let notes := if wrappers.isEmpty then notes else notes.map fun n => match n.reason with
    | .conv c (.body false) => if wrappers.contains n.decl then { n with reason := .conv c .wrapper } else n
    | _ => n
  pure (q'.mapDecls Decl.clearWants, notes ++ unboxedRemarks word table p q)

end Hpl.Unbox

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure UnboxP where
  index : PassCache.Facts.Index
  unbox : Bool
  target : Target.Target
  layout : Options.LayoutPolicy
  strictLayout : Bool
  allowBoxed : Bool
  gates : Gates
  abiDefs : NameSet
  fromC : NameSet

def unbox : Pass Unit (List Unbox.Note) phN phU :=
  let ks : List Knob := [.flatclo]
  { name := "unbox"
    Params := UnboxP
    params c _ := { index := c.facts.index, unbox := c.unbox, target := c.flags.targetOrHost, layout := c.layout, strictLayout := c.flags.strictLayout,
                    allowBoxed := c.flags.allowBoxed, gates := gates ks c, abiDefs := abiDefsOf c.pre, fromC := c.outside.fromC }
    finish := .snapS
    run := fun prm _ counted => do
      let ix := prm.index
      let off := prm.gates.off
      let (unboxed, remarks) ← if prm.unbox then
          let counted := if off .flatclo then counted else Unbox.Capture.prepare ix counted
          let table := Lower.Table.of prm.target.layout { flags := prm.layout } counted
          let counted ← match Unbox.Images.castSlots table (Lower.hinted table counted) with
            | .ok p => pure p
            | .error e => throw e.err
          let foreign := (Unbox.foreignEdges table prm.fromC.contains counted).map fun e =>
            ({ id := .foreignLayout, fn := e.decl, site := some s!"{e.decl}:x_{e.site}", msg := e.text,
               fix := .text "give the value a type whose parameter positions hold scalars or Lean objects without a structure inside, or call a function hpl compiles" } : Diag)
          unless foreign.isEmpty do
            throw (.diags foreign none s!"leaner: {foreign.length} foreign-layout error(s); nothing written")
          let visible : NameSet := counted.decls.foldl (fun s d => if ix.locals.contains d.name || prm.abiDefs.contains d.name then s.insert d.name else s) {}
          let (q, r) := Fresh.around counted
            (fun un q => match Unbox.lowerOnce q prm.target.bits table (fun n => visible.contains (un n)) (!off .flatclo) prm.strictLayout with
              | .ok (q', ns) => (q', Except.ok ns)
              | .error e => (q, .error e))
            (fun r a => a.map (·.map fun n => { n with decl := r n.decl }))
          match r with
          | .ok ns => pure (q, ns)
          | .error e => throw e.err
        else
          let exts := counted.extMap
          let defs : NameSet := counted.decls.foldl (·.insert ·.name) {}
          let toCopy (g : Name) : Option Name := ((exts[g]?).bind (·.copy)).filter defs.contains
          let p := counted.mapDecls fun d =>
            let d := Decl.clearWants d
            { d with body := d.body.rewriteLets fun _ e => match e with
              | .prim g xs => (toCopy g).map (.call · xs)
              | _ => none }
          match Unbox.Images.primitiveClosures p with
          | .ok q => pure (q, [])
          | .error e => throw e.err
      let allow := prm.allowBoxed
      let udiags : List Diag := remarks.filterMap fun n => n.reason.unboxed?.map fun (id, u, cl) =>
        { id, fn := n.decl, site := some s!"{n.decl}:x_{n.site}", msg := n.reason.render, severity := if allow then .warning else .error,
          fix := .remove u none (if cl then "@[c_layout]" else "@[unboxed]"),
          hint := some "the value is a heap cell at this point: hold the structure in an Array or another structure instead of a List or a type hpl keeps in Lean's layout, call a function hpl compiles (this module) instead of the one named, do not capture it in a closure" }
      let notes := (remarks.filter (·.reason.unboxed?.isNone)).map (·.note)
      unless udiags.isEmpty do
        if allow then item (.warn udiags)
        else throw (.diags udiags none s!"leaner: {udiags.length} @[unboxed] error(s); nothing written (-Z allow-boxed: warnings instead)")
      return (.out unboxed, notes) }

end Hpl.Pipeline.Passes
