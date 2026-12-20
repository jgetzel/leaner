module

public import Hpl.Front.RepLoops
import Gear.Fix
import Hpl.Front.CodeKit
import Hpl.Front.IR.ImagePlan
public import Lean.Expr
public import Hpl.Front.Boundary
public import Hpl.Front.IR.ClosureAbi
open Gear

public section

namespace Hpl

mutual
def Ty.Lean.expr? : Ty.Lean → Option Lean.Expr
  | .app h us as => (Ty.Lean.exprs? as).map fun es => Lean.mkAppN (.const h (us.map Lean.Level.ofNat)) es.toArray
  | .nat n => some (.lit (.natVal n))
  | .arrow d c => do some (.forallE `a (← Ty.Lean.expr? d) (← Ty.Lean.expr? c) .default)
  | .mdata .. | .other _ | .sized .. | .bounded .. | .var _ => none
def Ty.Lean.exprs? : List Ty.Lean → Option (List Lean.Expr)
  | [] => some []
  | t :: ts => do some ((← Ty.Lean.expr? t) :: (← Ty.Lean.exprs? ts))
end

def Ty.Lean.lossy : Ty.Lean → Bool
  | .sized _ t | .bounded _ t => Ty.Lean.lossy t
  | k => k.expr?.isNone

def Ty.Lean.closed (k : Ty.Lean) : Bool := !k.lossy

mutual
def Ty.Lean.binderIssue? : Ty.Lean → Option String
  | .mdata .. | .other _ => some "lossy"
  | .var _ | .nat _ => none
  | .sized _ t | .bounded _ t => Ty.Lean.binderIssue? t
  | .arrow a b => Ty.Lean.binderIssue? a <|> Ty.Lean.binderIssue? b
  | .app _ _ ts => Ty.Lean.binderIssues? ts
def Ty.Lean.binderIssues? : List Ty.Lean → Option String
  | [] => none
  | t :: ts => Ty.Lean.binderIssue? t <|> Ty.Lean.binderIssues? ts
end

def Ty.Datas.phantomOnly (datas : Ty.Datas) (t : Ty.Lean) : Bool := Id.run do
  let .app h _ args := t | return false
  if h == ``lcAny || args.isEmpty || t.openVar || t.binderIssue?.isSome then return false
  let some cs := datas.ctors? t | return false
  return !cs.isEmpty && cs.all fun fs => fs.all fun (_, k) =>
    !k.anyHead && !k.openVar && k.explicit && k.binderIssue?.isNone && !k.heads.contains h

def Rep.cellOf : Ty → Ty
  | .struct k _ => .adt (.cell k)
  | t => t

def Rep.leanOf : Ty.Lean → Ty
  | .app h [] [] =>
    if h == ``UInt8 then .u8 else if h == ``UInt16 then .u16 else if h == ``UInt32 || h == ``Char then .u32
    else if h == ``UInt64 then .u64 else if h == ``USize then .usize else if h == ``Float then .f64
    else if h == ``Float32 then .f32 else if h == ``Bool then .bool else .obj
  | _ => .obj

def Conv.matchesCoercion (c : Conv) (key : Ty.Lean) (src dst : Ty) : Bool :=
  c.planned && c.src.sameStorage src && c.dst.sameStorage dst && c.op key == (Conversion.coerce key src dst .ret none).op

def Conversion.matchesCoercion (c : Conversion) (key : Ty.Lean) (src dst : Ty) : Bool :=
  c.src.key == key && c.dst.key == key && c.src.lay.sameStorage src && c.dst.lay.sameStorage dst &&
    c.op == (Conversion.coerce key src dst c.edge c.site).op

inductive Rep.Decision where
  | missing
  | undecided
  | lean
  | layout (ty : Ty)
  | conflict
  deriving Inhabited, Repr

def TypeRow.decision (r : TypeRow) : Rep.Decision :=
  match r.rep with
  | none => .undecided
  | some none => .lean
  | some (some t) => .layout t

def Rep.Decision.merge : Decision → Decision → Decision
  | .missing, x | x, .missing => x
  | .undecided, .undecided => .undecided
  | .lean, .lean => .lean
  | .layout x, .layout y => if x.sameStorage y then .layout x else .conflict
  | _, _ => .conflict

structure Rep.Index where
  rows : Std.HashMap Ty.Lean Decision := {}

def Rep.Index.lookup (i : Index) (k : Ty.Lean) : Decision := i.rows.getD k .missing

def Rep.Index.insert (i : Index) (r : TypeRow) : Index :=
  { rows := i.rows.insert r.key ((i.lookup r.key).merge r.decision) }

def Program.repIndex (p : Program) : Rep.Index := p.types.foldl Rep.Index.insert {}

def Rep.sig (d : Decl) : List (Option Nat × Place.TL) :=
  d.params.zipIdx.map (fun ((_, t), i) => (some i, t)) ++ [(none, d.ret)]

def Rep.letsOf (d : Decl) : List (Var × Expr) :=
  d.body.collect fun
    | .let x _ _ e _ => [(x, e)]
    | _ => []

namespace Boundary

def erasedAt (declared : Ty.Lean) (declaredLay actualLay : Ty) (actual : Ty.Lean) : Bool :=
  declared == .anyTy && declaredLay == .obj && actualLay == .obj && actual.explicit && actual.closed &&
    actual.heads.all fun h => h != ``lcVoid && Ty.Lean.const h != .lbFrameTy

def Sigs.sigSite (s : Sigs) (f : Lean.Name) (pos : Option Nat) : Option Site :=
  if s.callbacks.contains f then some .callback
  else if let some k := s.entry f then some (.cloLeanEntry (pos.any (· < k)))
  else if s.visible f then some (if pos.isSome then .leanParam else .leanResult)
  else none

def Sigs.callSite (s : Sigs) (f : Lean.Name) (pos : Option Nat) (actual : Option (Ty × Ty.Lean)) : Option Site :=
  if s.callbacks.contains f then some .callback else
  (do
    let (key, lay) ← s.declared f pos
    let (alay, akey) ← actual
    guard (erasedAt key lay alay akey)
    return .erased) <|> s.sigSite f pos

end Boundary

namespace Rep

open Std (HashMap HashSet)

inductive Cost where
  | bounded
  | walk
  | build
  | unknown
  deriving Repr, BEq, Inhabited

def Cost.join (a b : Cost) : Cost :=
  if a == .walk || b == .walk then .walk
  else if a == .unknown || b == .unknown then .unknown
  else if a == .build || b == .build then .build
  else .bounded

structure Env where
  decls : HashMap Lean.Name Decl
  exts : HashMap Lean.Name ExtFn
  adts : HashMap Ty.Key AdtInfo
  cbs : HashSet Lean.Name
  visible : HashSet Lean.Name
  shaped : Thunk (HashSet Ty.Key) := Ty.leanShaped adts

def imageCost (adts : HashMap Ty.Key AdtInfo) (shaped : HashSet Ty.Key) (seen : List Ty.Key) (t : Ty) : Cost :=
  let policy := ImagePlan.Policy.native shaped
  if (policy.step false t).leg != .image then .bounded else
  match t with
  | .arr _ => .walk
  | .struct _ r =>
    r.fields.attach.foldl (fun acc ⟨p, _⟩ =>
      if !(p.1 matches .obj _) || (policy.fieldStep false r p.1 p.2).leg != .image then acc else acc.join (imageCost adts shaped seen p.2)) .bounded
  | .adt n | .sum n =>
    if _hs : seen.contains n then .walk else
    match _h : adts[n]? with
    | some a => a.ctors.foldl (fun acc r => r.fields.foldl (fun acc (s, u) =>
        if !(s matches .obj _) || (policy.fieldStep false r s u).leg != .image then acc else acc.join (imageCost adts shaped (n :: seen) u)) acc) .bounded
    | none => .unknown
  | _ => catchall% .bounded
termination_by (unseen adts.keys seen, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; exact unseen_lt_keys _h _hs)
    | (apply Prod.Lex.right; have := Rec.Of.sizeOf_snd_lt ‹_ ∈ r.fields›; simp; omega)

def imageCostOf (adts : HashMap Ty.Key AdtInfo) (t : Ty) : Cost := Id.run do
  let mut todo := [t]
  let mut reachable : HashMap Ty.Key AdtInfo := {}
  while let u :: rest := todo do
    todo := rest
    match u with
    | .struct _ r => todo := r.fields.map (·.2) ++ todo
    | .adt k | .sum k =>
      if reachable.contains k then continue
      let some a := adts[k]? | continue
      reachable := reachable.insert k a
      todo := a.fieldTys ++ todo
    | _ => catchall% pure ()
  return imageCost reachable (Ty.leanShaped reachable) [] t

def Env.of (p : Program) : Env :=
  let ds := p.declMap
  let visible := p.decls.foldl (fun (s : HashSet Lean.Name) d => match d.made with
    | (f, .hpl) :: _ | (f, .refined) :: _ => s.insert f
    | _ => s) {}
  let e : Env := { decls := ds, exts := p.extMap, adts := p.adtMap,
                   cbs := p.callbacks.foldl (fun s c => s.insert c.fn) {}, visible }
  e

def Env.entry (e : Env) (f : Lean.Name) : Option Nat := do
  let (_, .clo k) :: _ := (← e.decls[f]?).made | none
  some k

def Env.sigs (e : Env) : Boundary.Sigs :=
  { visible := e.visible.contains, callbacks := e.cbs, entry := e.entry,
    declared := fun f pos => do
      let d ← e.decls[f]?
      let t ← match pos with
        | some i => d.params[i]?.map Prod.snd
        | none => some d.ret
      guard (t.want.getD .obj == .obj)
      return (t.key, t.lay) }

def Env.sigSite (e : Env) (f : Lean.Name) (pos : Option Nat) : Option Boundary.Site := e.sigs.sigSite f pos

def Env.callSite (e : Env) (f : Lean.Name) (pos : Option Nat) (actual : Option Place.TL) : Option Boundary.Site :=
  e.sigs.callSite f pos (actual.map fun t => (t.lay, t.key))

def Env.argSite (e : Env) (f : Lean.Name) (i : Nat) (actual : Option Place.TL := none) : Option Boundary.Site :=
  if e.decls.contains f then e.callSite f i actual
  else (e.exts[f]?).bind (Boundary.extArgSite · i)

def Env.resultSite (e : Env) (f : Lean.Name) (actual : Option Place.TL := none) : Option Boundary.Site :=
  if e.decls.contains f then e.callSite f none actual
  else (e.exts[f]?).bind Boundary.extResultSite

inductive Read where
  | projection (slot : Slot)
  | field (i : Nat)
  | sum (c i : Nat)
  | element (op : AOp)
  deriving Repr, BEq

structure Port where
  edge : Conversion.Edge
  binder : Option Var := none
  index : Option Nat := none
  site : Option Boundary.Site := none
  read : Option Read := none
  deriving Inhabited

def Env.operand (e : Env) (x : Var) (t : Place.TL) (a : Expr) (i : Nat) (actual : Option Place.TL) : Port :=
  let port (edge : Conversion.Edge) (site : Option Boundary.Site := none) : Port :=
    { edge, binder := x, index := i, site }
  match a with
  | .call f _ => port (.arg f i) (e.argSite f i actual)
  | .prim f _ => port (.arg f i) ((e.exts[f]?).bind (Boundary.extArgSite · i))
  | .pap f _ _ _ =>
    let site : Option Boundary.Site := match e.decls[f]? with
      | some d =>
        if (e.entry f).any (i < ·) && d.formals[i]?.any (·.tl.lay == .obj) then some (.cloLeanEntry true)
        else some (.papArg true)
      | none => some (.papArg false)
    port (.capture f i) site
  | .ap .. => port (if i == 0 then .applyFn else .applyArg (i - 1)) (some .apArg)
  | .ctor c _ _ _ fs | .reuse _ c _ _ _ _ fs =>
    let j := if a matches .reuse .. then i - 1 else i
    if i == 0 && a matches .reuse .. then port .localValue else
    match fs[j]? with
    | some (s, _) => port (.field c s) (if t.key.leanOnly then some .taskPayload else none)
    | none => port .localValue
  | .mk _ | .vmk .. => port (.component i) (if t.key.leanOnly then some .taskPayload else none)
  | .op (.arr o _) _ => port (.operation o i)
  | .op (.clo o@(.call _)) _ => port (.arg o.ext.name i) (Boundary.extArgSite o.ext i)
  | _ => catchall% port .localValue

def Env.origin (e : Env) (types : HashMap Var Place.TL) (x : Var) (a : Expr) : Port :=
  let port (edge : Conversion.Edge) (site : Option Boundary.Site := none) (read : Option Read := none) : Port :=
    { edge, binder := x, site, read }
  let payload (y : Operand) : Option Boundary.Site := if types[y.var]?.any (·.key.leanOnly) then some .taskPayload else none
  match a with
  | .call f _ => port (.result f) (e.resultSite f types[x]?)
  | .prim f _ => port (.result f) ((e.exts[f]?).bind Boundary.extResultSite)
  | .op (.clo o) _ => port (.result o.ext.name) (Boundary.cloResultSite o)
  | .ap .. => port .applyResult (some .apArg)
  | .proj s y => port .localValue (payload y) (some (.projection s))
  | .field i y => port (.component i) (payload y) (some (.field i))
  | .vfield c i y => port (.component i) (payload y) (some (.sum c i))
  | .op (.arr o _) _ =>
    if o matches .get | .get! | .uget | .getBor | .getBor! | .ugetBor then
      port .localValue none (some (.element o))
    else port .localValue
  | _ => catchall% port .localValue

structure Edges where
  types : HashMap Var Place.TL
  defs : HashMap Var Port
  uses : HashMap Var (List Port)

def edges (e : Env) (d : Decl) : Edges :=
  let types := d.foldBinders (fun m x t => m.insert x t) ({} : HashMap Var Place.TL)
  let defs := d.params.zipIdx.foldl (fun (m : HashMap Var Port) ((x, _), i) =>
    m.insert x { edge := .param i, site := e.sigSite d.name i }) {}
  let defs := d.body.fold (fun m a => match a with
    | .jp j ps .. => ps.zipIdx.foldl (fun m ((x, _), i) => m.insert x { edge := .join j i }) m
    | _ => catchall% m) defs
  let defs := (letsOf d).foldl (fun m (x, a) => m.insert x (e.origin types x a)) defs
  let uses : List (Var × Port) := d.body.collect fun
    | .let x t _ a _ => a.ops.zipIdx.map fun (v, i) =>
      let actual := if v.cast.isNone && (a matches .call ..) then types[v.var]? else none
      (v.var, e.operand x t a i actual)
    | .jmp j ys => ys.zipIdx.map fun (v, i) => (v.var, { edge := .join j i })
    | .ret v => [(v.var, { edge := .ret, site := e.sigSite d.name none })]
    | .cases v .. => [(v.var, { edge := .scrut })]
    | .jp .. | .inc .. | .dec .. | .unreachable => []
  { types, defs, uses := uses.foldr (fun (x, u) m => m.insert x (u :: m.getD x [])) {} }

def reshapeCost (adts : HashMap Ty.Key AdtInfo) (shaped : HashSet Ty.Key) : Nat → Bool → Ty → Ty → Cost
  | 0, _, _, _ => .unknown
  | n + 1, slot, s, d =>
    if s.sameArrayStorage d then .bounded else
    match Conv.shape s d with
    | .ok .same => .bounded
    | .ok .unbox => if slot then .bounded else imageCost adts shaped [] d
    | .ok .box => if slot then .bounded else imageCost adts shaped [] s
    | .ok (.toFixedArr _ he de) | .ok (.toFixedFixed _ he de) | .ok (.ofFixed _ he de) => reshapeCost adts shaped n true he de
    | .ok (.fields fs) =>
      match s with
      | .struct _ r => fs.foldl (fun c (i, h, w) =>
          let param := (r.fields[i]?).any (r.paramAt ·.1)
          c.join (reshapeCost adts shaped n param h w)) .bounded
      | _ => catchall% .unknown
    | .ok (.ofCtor _ _) | .ok (.sums ..) | .ok .viaLean => (imageCost adts shaped [] s).join (imageCost adts shaped [] d)
    | .error _ => .unknown

def conversionCost (adts : HashMap Ty.Key AdtInfo) (shaped : HashSet Ty.Key) (c : Conv) : Cost :=
  if c.src == .obj || c.dst == .obj then
    if c.slot then .bounded else imageCost adts shaped [] c.held
  else reshapeCost adts shaped 256 false c.src c.dst

def cost (e : Env) (c : Conv) : Cost := conversionCost e.adts e.shaped.get c

structure Event where
  var : Var
  src : Option Var
  origin : Option Port
  uses : List Port
  plan : Conversion
  cost : Cost
  stale : Bool := false
  sites : List Boundary.Site := []

def requiring (s : Option Boundary.Site) : Option Boundary.Site := s.filter (Boundary.requires · |>.isSome)

def sourceSites (g : Edges) (y : Var) : List Boundary.Site := (requiring ((g.defs[y]?).bind (·.site))).toList

def useSites (g : Edges) (x : Var) : List Boundary.Site := (g.uses.getD x []).filterMap (requiring ·.site)

def nodeSites (g : Edges) (x : Var) (c : Conv) (y : Var) : List Boundary.Site :=
  match c.src == .obj, c.dst == .obj with
  | true, false => sourceSites g y
  | false, true => useSites g x
  | true, true | false, false => []

def stampSites (e : Env) (d : Decl) : Decl :=
  let g := edges e d
  { d with body := d.body.map { bind := fun x t ct a k => match a with
    | .conv c y => .let x t ct (if c.sites.isNone then .conv { c with sites := some (nodeSites g x c y.var) } y else a) k
    | _ => catchall% .let x t ct a k } }

def unstamped (d : Decl) : Bool := d.body.any fun | .let _ _ _ (.conv c _) _ => c.sites.isNone | _ => catchall% false

private def stampWith? (p : Program) (todo : List Bool) : Option Program :=
  if !todo.any id then none else
  let e := Env.of p
  some (p.withDecls ((p.decls.zip todo).map fun (d, u) => if u then stampSites e d else d))

def stampProgram (p : Program) : Program := (stampWith? p (p.decls.map unstamped)).getD p

def boundaryScan (d : Decl) : Bool × List (Var × Ty.Lean × Conv × Var) :=
  d.body.fold (fun (u, cs) c => match c with
    | .let x t _ (.conv cv y) _ => (u || cv.sites.isNone, cv.wordCand x t y ++ cs)
    | _ => catchall% (u, cs)) (false, [])

inductive Invalid where
  | unknownCost
  deriving Repr, BEq

def Event.invalid (c : Event) : List Invalid :=
  if c.cost == .unknown then [.unknownCost] else []

def event? (e : Env) (g : Edges) (x : Var) (t : Place.TL) (a : Expr) : Option Event := do
  match a with
  | .conv c y =>
    let src := ((g.types[y.var]?).map (·.key)).getD .anyTy
    let plan : Conversion := { src := ⟨src, c.src⟩, dst := ⟨t.key, c.dst⟩, edge := c.edge.getD .localValue, op := c.op t.key, site := c.sites.bind (·.head?) }
    let stale := c.planned && (!Ty.sameRep c.dst t.lay || (g.types[y.var]?).any (!Ty.sameRep c.src ·.lay))
    return { var := x, src := some y.var, origin := g.defs[y.var]?, uses := g.uses.getD x [], plan, cost := cost e c, stale, sites := c.sites.getD [] }
  | _ => catchall% none

def events (e : Env) (d : Decl) : List Event :=
  let g := edges e d
  d.body.collect fun
    | .let x t _ a _ => (event? e g x t a).toList
    | _ => catchall% []

end Rep


namespace Rep

def _root_.Hpl.Ty.Lean.fill (k : Ty.Lean) (e : Option Ty.Lean) : Ty.Lean :=
  if k == .anyTy then k.refineRead e else k

private structure KeyScan where
  changed : Bool := false
  erased : Bool := false

private def recordKey (t : Place.TL) (key : Ty.Lean) : StateM KeyScan Place.TL := do
  if key == .anyTy then modify fun s => { s with erased := true }
  if key == t.key && t.facts.object.isNone then return t
  let q := t.withKey key
  if key != t.key || q.facts.object != t.facts.object then modify fun s => { s with changed := true }
  return q

private def initialType (t : Place.TL) : StateM KeyScan Place.TL :=
  recordKey t (t.key.eraseVars.refineRead t.lay.leanKey?)

private def ownKeysCode (keys : Lean.PersistentHashMap Var Ty.Lean) (c : Code) : StateM KeyScan Code :=
  Code.walkM (ρ := Lean.PersistentHashMap Var Ty.Lean) (fun keys c fc => do
    match fc with
    | .let x t ct e k =>
      let key := match e with
        | .reset _ y _ => keys.findD y.var t.key
        | .conv cv y => (Ty.Lean.converted cv ((keys.findD y.var t.key).refineRead cv.src.leanKey?) t.key).refineRead cv.dst.leanKey?
        | _ => catchall% t.key.eraseVars.refineRead t.lay.leanKey?
      let t ← recordKey t key
      let k ← k (keys.insert x key)
      return if (← get).changed then .let x t ct e k else c
    | .jp j ps jc b k =>
      let ps ← ps.mapM fun (p, t) => return (p, ← initialType t)
      return .jp j ps jc (← b (ps.foldl (fun m (p, t) => m.insert p t.key) keys)) (← k keys)
    | _ => catchall% return (← (fc.map (· keys)).seq).embed) keys c

private def initialKeys (d : Decl) : StateM KeyScan Decl := do
  let formals ← d.formals.mapM fun p => return { p with tl := ← initialType p.tl }
  let ret ← initialType d.ret
  let body ← ownKeysCode (formals.foldl (fun m p => m.insert p.x p.tl.key) {}) d.body
  return if (← get).changed then { d with formals, ret, body } else d

abbrev Evidence (α : Type) [BEq α] [Hashable α] := Std.HashMap α (Option Ty.Lean)

def Evidence.note [BEq α] [Hashable α] (m : Evidence α) (x : α) (e : Ty.Lean) : Evidence α :=
  let e := e.eraseVars
  if e.opaqueKey then m else
  match m[x]? with
  | none => m.insert x (some e)
  | some none => m
  | some (some a) => m.insert x (a.mergeEvidence? e)

def Evidence.agreed [BEq α] [Hashable α] (m : Evidence α) : Std.HashMap α Ty.Lean :=
  m.fold (fun r x e => match e with | some k => r.insert x k | none => r) {}

abbrev KeyNode := Lean.Name × Option Var

inductive KeyTransfer where
  | copy
  | source (cv : Conv)
  | result (cv : Conv)

def KeyTransfer.apply : KeyTransfer → Ty.Lean → Ty.Lean
  | .copy, k => k
  | .result _cv, k => k.unbounded
  | .source cv, k =>
    if cv.undecided .anyTy k then .anyTy else
    match cv.kind k with
    | .natSmall => .natTy
    | .natBox | .retag | .reshape => .anyTy
    | .box | .unbox | .rebox => k.unbounded

private def normalizeNat (cv : Option Conv) (k : Ty.Lean) : Ty.Lean :=
  if !k.isNat then k else match cv with
  | none => k
  | some cv => match cv.kind k with
    | .natBox | .natSmall => Ty.Lean.converted cv k .anyTy
    | .box | .unbox | .rebox | .retag | .reshape => k

abbrev KeyEdge := KeyNode × KeyNode × KeyTransfer

abbrev Params := Std.HashMap Lean.Name (Array (Option Var × Ty.Lean))

private def evidenceScope (guards : Std.HashSet Var) : Code.Scope (Option (Std.HashSet Var)) where
  letK xs x _ _ := xs.map (·.insert x)
  jpBody xs _ ps _ := xs.map fun s => ps.foldl (fun s p => s.insert p.1) s
  alt xs x tag := if tag == 1 && guards.contains x.var then some {} else xs
  dflt xs x tags := if guards.contains x.var && !tags.contains 1 then some {} else xs

def evidence (params : Params) (rets : Std.HashMap Lean.Name Ty.Lean) (d : Decl) : Evidence Var × Evidence Unit × List KeyEdge :=
  let keys := d.keyMap
  let key (x : Var) := keys.getD x .anyTy
  let node (x : Var) : KeyNode := (d.name, some x)
  let (jps, cvs, guards) := d.body.fold (fun (jps, cvs, guards) c => match c with
    | .jp j ps .. => (jps.insert j (ps.map (·.1)), cvs, guards)
    | .let x t _ (.conv cv _) _ => (jps, if t.key == .anyTy then cvs.insert x cv else cvs, guards)
    | .let x _ _ (.op (.clo (.test ..)) [_]) _ => (jps, cvs, guards.insert x)
    | .let x _ _ (.var y) _ => (jps, cvs, if guards.contains y.var then guards.insert x else guards)
    | _ => catchall% (jps, cvs, guards)) (({} : Std.HashMap JoinId (List Var)), ({} : Std.HashMap Var Conv), ({} : Std.HashSet Var))
  let add := fun (st : Evidence Var × Evidence Unit × List KeyEdge) (x : Var) (src : KeyNode) (k : Ty.Lean) (op : KeyTransfer) =>
    if key x != .anyTy then st else
    let (ev, rs, es) := st
    if k == .anyTy then (ev, rs, (src, node x, op) :: es)
    else (ev.note x (normalizeNat cvs[x]? (op.apply k)), rs, es)
  d.body.foldScoped .altsFirst (evidenceScope guards) (fun locals st c =>
    let use (s : Evidence Var × Evidence Unit × List KeyEdge) (x : Var) (src : KeyNode) (k : Ty.Lean) (op : KeyTransfer) :=
      if locals.all (·.contains x) then add s x src k op else s
    match c with
    | .let x t _ (.conv cv y) _ =>
      let st := add st x (node y.var) (key y.var) (.result cv)
      if cv.layKind matches .retag | .reshape then st else use st y.var (node x) t.key (.source cv)
    | .let x _ _ (.reset _ y _) _ => add st x (node y.var) (key y.var) .copy
    | .let x _ _ (.call f ys) _ | .let x _ _ (.prim f ys) _ | .let x _ _ (.pap f _ _ ys) _ =>
      let pap := c matches .let _ _ _ (.pap ..) _
      let ps := params.getD f #[]
      let st := if pap || ps.size == ys.length then ys.zipIdx.foldl (fun st (y, i) =>
        match ps[i]? with
        | none => st
        | some (none, k) => if k == .anyTy then st else use st y.var (f, none) k .copy
        | some (p, k) => use st y.var (f, p) k .copy) st else st
      if pap then st else match rets[f]? with
      | some k => add st x (f, none) k .copy
      | none => st
    | .jmp j ys => ((jps.getD j []).zip ys).foldl (fun st (p, y) => use st y.var (node p) (key p) .copy) st
    | .ret y =>
      if locals.isSome || d.ret.key != .anyTy then st else
      let (ev, rs, es) := st
      let k := key y.var
      if k == .anyTy then (ev, rs, (node y.var, (d.name, none), .copy) :: es)
      else (ev, rs.note () k, es)
    | _ => catchall% st) none ({}, {}, [])

private structure KeyGraph where
  seeds : Evidence KeyNode := {}
  readers : Std.HashMap KeyNode (List (KeyNode × KeyTransfer)) := {}
  conversions : Std.HashMap KeyNode Conv := {}

private def KeyGraph.add (params : Params) (rets : Std.HashMap Lean.Name Ty.Lean) (g : KeyGraph) (d : Decl) : KeyGraph :=
  let (ev, rs, es) := evidence params rets d
  let seeds := ev.fold (fun m x k => m.insert (d.name, some x) k) g.seeds
  let seeds := match rs[()]? with
    | some k => seeds.insert (d.name, none) k
    | none => seeds
  es.foldl (fun g (src, dst, op) =>
    let conversions := match op with
      | .result cv => g.conversions.insert dst cv
      | .source _ | .copy => g.conversions
    { g with conversions, readers := g.readers.insert src ((dst, op) :: g.readers.getD src []) }) { g with seeds }

private abbrev Fact := KeyNode × Option Ty.Lean

private def KeyGraph.propagate (g : KeyGraph) (st : Evidence KeyNode × List Fact × Nat) : Evidence KeyNode × List Fact × Nat :=
  let (known, todo, left) := st
  todo.foldl (fun st (x, k) =>
    (g.readers.getD x []).foldl (fun st (y, op) =>
      let (known, next, left) := st
      let fact := k.map fun t => normalizeNat g.conversions[y]? (op.apply t)
      if fact.any (·.opaqueKey) then st else
      let old := known[y]?
      let merged := match old with
        | none => fact
        | some v => do (← v).mergeEvidence? (← fact)
      if old == some merged then st else
      let known := known.insert y merged
      if g.readers.contains y then (known, (y, if merged.isNone then none else fact) :: next, left - 1)
      else (known, next, left)) st) (known, [], left)

private def KeyGraph.solve (g : KeyGraph) : Evidence KeyNode :=
  let variants := 2 * g.seeds.size + g.conversions.size + 1
  (Fix.shrink (·.2.2) g.propagate (g.seeds, g.seeds.toList, variants * g.readers.size)).1

private def ownKeysProgram? (exts : List ExtFn) (ds : List Decl) : Option (List Decl) := Id.run do
  let mut first := #[]
  let mut opens := #[]
  let mut edited := false
  for d in ds do
    let (q, scan) := (initialKeys d).run {}
    first := first.push q
    if scan.erased then opens := opens.push q
    edited := edited || scan.changed
  if opens.isEmpty then return if edited then some first.toList else none
  let mut params : Params := {}
  let mut rets : Std.HashMap Lean.Name Ty.Lean := {}
  for e in exts do
    if let some (ps, r) := e.keys then
      params := params.insert e.name (ps.toArray.map (none, ·))
      rets := rets.insert e.name r
  for d in first do
    params := params.insert d.name (d.params.toArray.map fun (x, t) => (some x, t.key))
    rets := rets.insert d.name d.ret.key
  let g := opens.foldl (KeyGraph.add params rets) {}
  let hints := g.solve.agreed
  if hints.isEmpty then return if edited then some first.toList else none
  let changed := hints.fold (fun (s : Std.HashSet Lean.Name) x _ => s.insert x.1) {}
  return some <| first.toList.map fun d =>
    if !changed.contains d.name then d else
    let fill (x : Option Var) (t : Place.TL) := t.withKey (t.key.fill hints[(d.name, x)]?)
    { d.mapTL (fun x t => fill (some x) t) with ret := fill none d.ret }

end Rep

private def Program.ownKeys? (p : Program) : Option Program :=
  (Rep.ownKeysProgram? p.exts p.decls).map p.withDecls

def Program.ownKeys (p : Program) : Program := p.ownKeys?.getD p

def Program.settle? (p : Program) : Except (Lean.Name × Var × String) (Option Program) :=
  let edited := p.ownKeys?
  let q := edited.getD p
  let scans := q.decls.map Rep.boundaryScan
  match (q.decls.zip scans).findSome? fun (d, _, cs) => (d.undecidedIn cs.reverse).map fun (x, why) => (d.name, x, why) with
  | some e => .error e
  | none => .ok (Rep.stampWith? q (scans.map (·.1)) <|> edited)

def Program.settle (p : Program) : Except (Lean.Name × Var × String) Program :=
  p.settle?.map (·.getD p)

end Hpl
