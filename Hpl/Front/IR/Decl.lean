module

public import Hpl.Front.IR.Code
public import Hpl.Front.IR.Made
public import Gear.Graph
public import Std.Data.TreeMap.Basic
import Std.Data.HashMap.AdditionalOperations
import Std.Data.TreeMap.AdditionalOperations
public import Lean.Data.Json.FromToJson.Basic
public import Gear.CText
import Hpl.Front.CatchAll
open Gear

namespace Hpl

public section

def AdtInfo.identical (a b : AdtInfo) : Bool :=
  a.name == b.name && a.deep == b.deep && a.byValue == b.byValue &&
  a.ctors.isEqv b.ctors Ty.sameRecord

end

namespace Exact

local instance : BEq Ty := ⟨Ty.sameStorage⟩
deriving instance BEq for CArg, CRet, ExtParam, ExtKind, ExtFn

end Exact

public section

def ExtFn.identical (a b : ExtFn) : Bool := a == b

inductive ShapeFact where
  | ctor (cidx objs usize ssize : Nat)
  | oneCell (tag scalar fields : Nat)
  | noScalar
  deriving Repr, Inhabited, BEq

instance : Repr ByteArray := ⟨fun b p => Repr.addAppParen ("ByteArray.mk " ++ reprArg b.data) p⟩

inductive Baked.Ref where
  | box (n : Nat)
  | obj (i : Nat)
  deriving Repr, Inhabited, BEq, Hashable

inductive Baked.Obj where
  | ctor (tag : Nat) (fs : Array Baked.Ref) (data : ByteArray)
  | thunk (v : Baked.Ref)
  | str (s : String)
  | arr (xs : Array Baked.Ref)
  | sarr (esize : Nat) (n : Nat) (data : ByteArray)
  | big (k : Int)
  | clo (fn : Lean.Name) (sym : Option String) (arity : Nat) (fs : Array Baked.Ref)
  deriving Repr, Inhabited, BEq, Hashable

structure Baked where
  objs : Array Baked.Obj := #[]
  root : Baked.Ref
  deriving Repr, Inhabited, BEq, Hashable

def Baked.mapClosures (b : Baked) (f : Lean.Name → Lean.Name) : Baked :=
  { b with objs := b.objs.map fun
    | .clo n s a fs => .clo (f n) s a fs
    | o => catchall% o }

def Baked.closures (b : Baked) : List (Lean.Name × Nat × Nat) :=
  b.objs.foldr (fun o xs => match o with
    | .clo n _ a fs => (n, a, fs.size) :: xs
    | _ => catchall% xs) []

inductive Decl.Global where
  | value
  | init
  deriving Repr, Inhabited, BEq, Hashable, Lean.ToJson

namespace PassCache
open Lean

structure NameFact where
  div : Bool := false
  noinline : Bool := false
  present : Bool := false
  total : Bool := false
  noEffect : Bool := false
  init : Bool := false
  noPanic : Bool := false
  lifted : Bool := false
  deriving BEq, Hashable, Inhabited, Repr, ToJson

end PassCache

structure Decl.BodyFacts where
  loop : Bool := false
  loopJps : List JoinId := []
  assigned : List Var := []
  deriving Repr, Inhabited

inductive Decl.JoinDriver where
  | drv (j0 : Lean.Name) (r0 : Var) (j1 : Lean.Name) (body : Code) (facts : Decl.BodyFacts)
  | refused (why : String)
  deriving Repr, Inhabited

inductive Decl.ParDriver where
  | drv (arr lo hi : Var)
  | refused (why : String)
  deriving Repr, Inhabited

structure Decl.SlotPlan where
  x : Var
  ty : Ty
  bind : List (Var × Nat) := []
  comps : List (Var × List (Option Var)) := []
  io : List (Lean.Name × Nat × Ty) := []
  deriving Repr, Inhabited

structure Decl.Facts where
  body : Decl.BodyFacts := {}
  emptyArr : Bool := false
  inRegion : Bool := false
  parCalls : List Lean.Name := []
  par : Option Decl.ParDriver := none
  join : Option Decl.JoinDriver := none
  io : Option Var := none
  slot : Option Decl.SlotPlan := none
  objEntry : Bool := false
  deriving Repr, Inhabited

structure Decl.Param where
  x : Var
  tl : Place.TL
  mode : Option Mode := none
  borrowed : Bool := false
  lent : Bool := false
  assumed : Bool := false
  acomps : Option (List Bool) := none
  bound : Option Nat := none
  uncopyable : Bool := false
  deriving Repr, Inhabited

instance : BEq Decl.Param where
  beq p q := p.x == q.x && p.tl.beq q.tl && p.mode == q.mode && p.borrowed == q.borrowed && p.lent == q.lent &&
    p.assumed == q.assumed && p.acomps == q.acomps && p.bound == q.bound && p.uncopyable == q.uncopyable

def Decl.Param.binder (p : Decl.Param) : Var × Place.TL := (p.x, p.tl)

def Decl.Param.plain (p : Var × Place.TL) : Decl.Param := { x := p.1, tl := p.2 }

def Decl.Param.declared (m : Mode) : Option Mode := if m.isDefault then none else some m

inductive Decl.WriteAuthority where
  | inferred
  | guarded (spare : Bool)
  deriving Repr, Inhabited, BEq

inductive Decl.WriteOp where
  | prim (name : Lean.Name)
  | op (op : HplOp)
  deriving Repr, Inhabited

instance : BEq Decl.WriteOp where
  beq a b := match a, b with
    | .prim f, .prim g => f == g
    | .op (.arr o t), .op (.arr p u) => o == p && t.sameStorage u
    | .op o, .op p => o == p
    | _, _ => false

structure Decl.Write where
  op : WriteOp
  args : List Operand
  target : Var
  authority : WriteAuthority
  deriving Repr, Inhabited, BEq

def Decl.Write.expr (w : Write) : Expr := match w.op with
  | .prim f => .prim f w.args
  | .op o => .op o w.args

def Decl.Write.spare (w : Write) : Bool := w.authority == .guarded true

def Decl.Write.matchesExpr (w : Write) : Expr → Bool
  | .prim f xs => w.op == .prim f && w.args == xs
  | .op o xs => w.op == .op o && w.args == xs
  | _ => catchall% false

structure Decl.Writes where
  private mk ::
  private sites : Std.TreeMap Var Write
  deriving BEq, Repr, Inhabited

namespace Decl.Writes

def empty : Writes := ⟨{}⟩

instance : EmptyCollection Writes := ⟨empty⟩

def ofRows? (rows : List (Var × Write)) : Option Writes := do
  let m := Std.TreeMap.ofList rows
  guard (m.size == rows.length && rows.all fun (_, w) => w.args.any (·.var == w.target))
  return ⟨m⟩

def rows (w : Writes) := w.sites.toList

def isEmpty (w : Writes) := w.sites.isEmpty

def at? (w : Writes) (x : Var) (e : Expr) : Option Write :=
  w.sites[x]?.filter (·.matchesExpr e)

def add (w : Writes) (x : Var) (e : Expr) (target : Var) (authority : WriteAuthority) : Writes :=
  match e with
  | .prim f xs => ⟨w.sites.insert x ⟨.prim f, xs, target, authority⟩⟩
  | .op o xs => ⟨w.sites.insert x ⟨.op o, xs, target, authority⟩⟩
  | _ => catchall% w

def mapExpr (w : Writes) (f : Var → Expr → Expr) : Writes :=
  if w.isEmpty then w else
  w.sites.foldl (fun acc x a => acc.add x (f x a.expr) a.target a.authority) ({} : Writes)

def keep (w : Writes) (p : Var → Write → Bool) : Writes := ⟨w.sites.filter p⟩

def withoutSpare (w : Writes) : Writes :=
  ⟨w.sites.map fun _ a => if a.spare then { a with authority := .guarded false } else a⟩

def instTy (w : Writes) (ts : List Place.LTy) : Writes :=
  if ts.isEmpty then w else ⟨w.sites.map fun _ a => { a with args := a.args.map (Operand.instTy ts) }⟩

def current (w : Writes) (body : Code) : Writes :=
  if w.isEmpty then w else
  body.fold (fun s c => match c with
    | .let x _ _ e _ => match w.at? x e with
      | some a => ⟨s.sites.insert x a⟩
      | none => s
    | _ => s) ({} : Writes)

end Decl.Writes

abbrev Decl.ReleaseSpine := List (Nat × List Nat)

structure Decl.Releases where
  private mk ::
  private exclusive : Std.TreeMap Var (Option Decl.ReleaseSpine)
  deriving BEq, Repr, Inhabited

namespace Decl.Releases

def empty : Releases := ⟨{}⟩

instance : EmptyCollection Releases := ⟨empty⟩

def ofRows? (rows : List (Var × Option ReleaseSpine)) : Option Releases := do
  let m := Std.TreeMap.ofList rows
  guard (m.size == rows.length)
  return ⟨m⟩

def rows (r : Releases) := r.exclusive.toList

def keys (r : Releases) := r.exclusive.keys

def isEmpty (r : Releases) := r.exclusive.isEmpty

def isExclusive (r : Releases) (x : Var) := r.exclusive.contains x

def spine? (r : Releases) (x : Var) := r.exclusive[x]?.join

def addExclusive (r : Releases) (x : Var) (spine : Option ReleaseSpine) : Releases :=
  ⟨r.exclusive.insert x spine⟩

def keep (r : Releases) (p : Var → Bool) : Releases :=
  ⟨r.exclusive.filter fun x _ => p x⟩

end Decl.Releases

structure Decl where
  name : Lean.Name
  tvars : List Nat := []
  formals : List Decl.Param
  retHead : Lean.Name := .anonymous
  ret : Place.TL
  body : Code
  rmode : Mode := {}
  noAlloc : Bool := false
  nonblocking : Bool := false
  cold : Bool := false
  fused : Bool := false
  mapLoop : Bool := false
  internal : Bool := false
  cinline : Bool := false
  ccold : Bool := false
  entry : Bool := false
  once : Bool := false
  baked : Option Baked := none
  global : Option Decl.Global := none
  writes : Decl.Writes := {}
  releases : Decl.Releases := {}
  resets : List Var := []
  xrmode : Mode := {}
  shapes : List (Var × ShapeFact) := []
  voids : List Nat := []
  made : List (Lean.Name × Made) := []
  facts : Option Decl.Facts := none
  deriving Repr, Inhabited

def Decl.uniq (d : Decl) : List Var := (d.writes.rows.map (·.2.target)).eraseDups

def Decl.frees (d : Decl) : List Var := d.releases.keys

def Decl.bakedClosures (d : Decl) : List (Lean.Name × Nat × Nat) := d.baked.toList.flatMap (·.closures)

def Decl.params (d : Decl) : List (Var × Place.TL) := d.formals.map Param.binder

def Decl.borrowed (d : Decl) : List Var := d.formals.filterMap fun p => if p.borrowed then some p.x else none

def Decl.lent (d : Decl) : List Var := d.formals.filterMap fun p => if p.lent then some p.x else none

def Decl.assumed (d : Decl) : List Var := d.formals.filterMap fun p => if p.assumed then some p.x else none

def Decl.acomps (d : Decl) : List (Var × List Bool) := d.formals.filterMap fun p => p.acomps.map (p.x, ·)

def Decl.bounds (d : Decl) : List (Var × Nat) := d.formals.filterMap fun p => p.bound.map (p.x, ·)

def Decl.uncopyable (d : Decl) : List Var := d.formals.filterMap fun p => if p.uncopyable then some p.x else none

def Decl.hasAssumptions (d : Decl) : Bool := d.formals.any (·.assumed)

def Decl.pmodes (d : Decl) : List (Var × Mode) := d.formals.filterMap fun p => p.mode.map (p.x, ·)

def Decl.isBorrowed (d : Decl) (x : Var) : Bool := d.formals.any fun p => p.x == x && p.borrowed

def Decl.mode? (d : Decl) (x : Var) : Option Mode := (d.formals.find? (·.x == x)).bind (·.mode)

def Decl.hasModes (d : Decl) : Bool := d.formals.any (·.mode.isSome)

def Decl.origin (d : Decl) : Lean.Name := (d.made.getLast?.map (·.1)).getD d.name

def Decl.natRet (d : Decl) : Bool := d.retHead == ``Nat

def Decl.computedOnce (d : Decl) : Bool := d.once || d.global.isSome

def Decl.beqBy (code : Code → Code → Bool) (a b : Decl) : Bool :=
  let ⟨name, tvars, formals, retHead, ret, body, rmode, noAlloc, nonblocking, cold, fused,
    mapLoop, internal, cinline, ccold, entry, once, baked, global, writes, releases, resets,
    xrmode, shapes, voids, made, facts⟩ := a
  name == b.name && tvars == b.tvars && formals == b.formals &&
    retHead == b.retHead && ret.beq b.ret && code body b.body &&
    rmode == b.rmode && noAlloc == b.noAlloc && nonblocking == b.nonblocking && cold == b.cold && fused == b.fused &&
    mapLoop == b.mapLoop && internal == b.internal && cinline == b.cinline && ccold == b.ccold && entry == b.entry && once == b.once && baked == b.baked && global == b.global &&
    writes == b.writes && releases == b.releases && resets == b.resets &&
    xrmode == b.xrmode && shapes == b.shapes && voids == b.voids && made == b.made && facts.isNone && b.facts.isNone

def Decl.mapTL (T : Var → Place.TL → Place.TL) (d : Decl) : Decl :=
  { d with formals := d.formals.map fun p => { p with tl := T p.x p.tl }, body := d.body.mapTL T }

@[inline] def Decl.foldBinders {β : Type} (f : β → Var → Place.TL → β) (b : β) (d : Decl) : β :=
  d.body.foldBinders f (d.formals.foldl (fun b q => f b q.x q.tl) b)

def Decl.slotMap (get : Place.TL → Option Ty) (d : Decl) : Std.HashMap Var Ty :=
  d.foldBinders (fun m x t => match get t with | some w => m.insertIfNew x w | none => m) {}

def Code.keyMap (ps : List (Var × Place.TL)) (c : Code) : Std.HashMap Var Ty.Lean :=
  c.foldBinders (fun m x t => m.insert x t.key) (ps.foldl (fun m q => m.insert q.1 q.2.key) {})

def Decl.keyMap (d : Decl) : Std.HashMap Var Ty.Lean :=
  d.foldBinders (fun m x t => m.insert x t.key) {}

def Decl.keySig (d : Decl) : List Ty.Lean × Ty.Lean := (d.formals.map (·.tl.key), d.ret.key)

def Ty.Lean.arguments : Ty.Lean → List Ty.Lean
  | .arrow a b => a :: Ty.Lean.arguments b
  | .mdata _ t => Ty.Lean.arguments t
  | _ => []

abbrev Ty.Lean.Subst := List (Nat × Ty.Lean)

def Ty.Lean.opaqueKey (t : Ty.Lean) : Bool := t == .anyTy || t == .erasedTy

mutual
def Ty.Lean.matchKey? (σ : Ty.Lean.Subst) (p t : Ty.Lean) (infer := false) : Option Ty.Lean.Subst := do
  if infer && (p.opaqueKey || t.opaqueKey) then return σ
  match p, t with
  | .var i, t =>
    let some u := σ.lookup i | return (i, t) :: σ
    if t == u then return σ
    guard infer
    let k ← Ty.Lean.mergeEvidence? u t
    return (i, k) :: σ.filter (·.1 != i)
  | .app f us ps, .app g vs ts =>
    if f == g && Ty.Lean.compatibleLevels us vs infer then Ty.Lean.matchKeys? σ ps ts infer else none
  | .arrow p q, .arrow t u => Ty.Lean.matchKey? (← Ty.Lean.matchKey? σ p t infer) q u infer
  | .mdata x p, .mdata y t => if x == y then Ty.Lean.matchKey? σ p t infer else none
  | .sized n p, .sized m t | .bounded n p, .bounded m t => if n == m then Ty.Lean.matchKey? σ p t infer else none
  | p, t => if p == t then some σ else none
def Ty.Lean.matchKeys? (σ : Ty.Lean.Subst) (ps ts : List Ty.Lean) (infer := false) : Option Ty.Lean.Subst :=
  match ps, ts with
  | [], [] => some σ
  | p :: ps, t :: ts => do Ty.Lean.matchKeys? (← Ty.Lean.matchKey? σ p t infer) ps ts infer
  | _, _ => none
end

mutual
def Ty.Lean.hasVar : Ty.Lean → Bool
  | .var _ => true
  | .app _ _ as => Ty.Lean.haveVar as
  | .arrow a b => Ty.Lean.hasVar a || Ty.Lean.hasVar b
  | .mdata _ t | .sized _ t | .bounded _ t => Ty.Lean.hasVar t
  | .nat _ | .other _ => false
def Ty.Lean.haveVar : List Ty.Lean → Bool
  | [] => false
  | t :: ts => Ty.Lean.hasVar t || Ty.Lean.haveVar ts
end

def Ty.Lean.explicit (t : Ty.Lean) : Bool :=
  !t.opaqueKey

def Ty.Lean.refineRead (read : Ty.Lean) (evidence : Thunk (Option Ty.Lean)) : Ty.Lean := Id.run do
  if !read.anyHead then return read
  let some k := evidence.get.filter Ty.Lean.explicit | return read
  return (read.mergeEvidence? k).getD read

mutual
def Ty.Lean.erase : Ty.Lean → Ty.Lean
  | .var _ => .anyTy
  | .app h us as => .app h us (Ty.Lean.erases as)
  | .arrow a b => .arrow (Ty.Lean.erase a) (Ty.Lean.erase b)
  | .mdata s t => .mdata s (Ty.Lean.erase t)
  | .sized n t => .sized n (Ty.Lean.erase t)
  | .bounded b t => .bounded b (Ty.Lean.erase t)
  | t@(.nat _) | t@(.other _) => t
def Ty.Lean.erases : List Ty.Lean → List Ty.Lean
  | [] => []
  | t :: ts => Ty.Lean.erase t :: Ty.Lean.erases ts
end

def Ty.Lean.eraseVars (t : Ty.Lean) : Ty.Lean := if t.openVar then t.erase else t

def Ty.Lean.unbounded : Ty.Lean → Ty.Lean
  | .bounded _ t => Ty.Lean.unbounded t
  | t => catchall% t

def Ty.Lean.converted (c : Conv) (src cur : Ty.Lean) (use : Option Ty.Lean := none) : Ty.Lean :=
  let k := (cur.eraseVars.refineRead (some src.unbounded.eraseVars)).refineRead (use.filter (!·.hasVar))
  match c.kind k with
  | .natBox => .natTy
  | .natSmall => match c.dst.bound? with
    | some b => .bounded b .natTy
    | none => k
  | .box | .unbox | .rebox | .retag | .reshape => k

def Ty.boxedCell (t : Ty) : Bool := t matches .u32 | .u64 | .usize | .f64 | .f32

def Conv.wordEnds (c : Conv) : Bool :=
  c.mode == .copy && (c.src == .obj && c.dst.boxedCell || c.src == .usize && c.dst == .obj)

def Conv.undecided (c : Conv) (src dst : Ty.Lean) : Bool :=
  c.wordEnds && (if c.src == .obj then
      dst.isNat && src.explicit && !src.isNat || !dst.isNat && src.isNat
    else !dst.isNat && !dst.explicit && (src.isNat || !src.explicit))

def Conv.wordCand (x : Var) (t : Place.TL) (c : Conv) (y : Operand) : List (Var × Ty.Lean × Conv × Var) :=
  if c.wordEnds && !t.key.isNat then [(x, t.key, c, y.var)] else []

def Decl.undecidedIn (d : Decl) (cands : List (Var × Ty.Lean × Conv × Var)) : Option (Var × String) :=
  if cands.isEmpty then none else
  let srcs : Std.HashSet Var := cands.foldl (fun s q => s.insert q.2.2.2) {}
  let keys : Std.HashMap Var Ty.Lean := d.foldBinders (fun m x t => if srcs.contains x then m.insert x t.key else m) {}
  cands.findSome? fun (x, k, c, y) =>
    let s := keys.getD y .anyTy
    if c.undecided s k then some (x, s!"x_{y} : {s} @{c.src.show} to {k} @{c.dst.show}") else none

def Ty.Lean.substitution? (params : List Ty.Lean) (ret : Ty.Lean) (args : List (Option Ty.Lean))
    (expected : Option Ty.Lean) (onlyVars := false) : Option (List Ty.Lean) := do
  guard (params.length == args.length)
  let σ ← ((ret :: params).zip (expected :: args)).foldlM (init := []) fun σ (p, a) =>
    match a with
    | some t => if onlyVars && !p.hasVar then some σ else Ty.Lean.matchKey? σ p t onlyVars
    | none => some σ
  return (List.range (σ.foldl (fun n q => max n (q.1 + 1)) 0)).map fun i => (σ.lookup i).getD (.var i)

def Ty.Lean.specialize? (params : List Ty.Lean) (ret : Ty.Lean) (args : List (Option Ty.Lean))
    (expected : Option Ty.Lean) : Option (List Ty.Lean × Ty.Lean) := do
  let ts ← Ty.Lean.substitution? params ret args expected
  if ts.isEmpty then return (params, ret)
  return (params.map (·.inst ts), ret.inst ts)

def Ty.Key.fieldOwner? : Ty.Key → Option Ty.Lean
  | .lean k => some k
  | .tuple k | .cell k => k.fieldOwner?
  | .fixed .. | .lb => none

def Ty.leanKey? : Ty → Option Ty.Lean
  | .struct n _ | .adt n | .sum n => if n matches .cell _ then none else n.fieldOwner?
  | _ => catchall% none

def Ty.fieldOwner (t : Ty) (key : Ty.Lean) : Ty.Lean := Id.run do
  let some k := (match t with
    | .struct n _ | .adt n | .sum n => n.fieldOwner?
    | _ => catchall% none) | return key
  if key == k || key == .erasedTy || k.hasVar then return key
  if let .app ``lcAny _ args := key then
    if args.isEmpty then return k
    let .app h us _ := k | return key
    return ((Ty.Lean.app h us args).mergeEvidence? k).getD key
  let some ts := Ty.Lean.substitution? [] key [] (some k) true | return key
  return ((key.inst ts).mergeEvidence? k).getD key

def Place.TL.instKeys (ts : List Ty.Lean) (tl : Place.TL) : Place.TL :=
  if ts.isEmpty then tl else
  let dst := tl.withKey (tl.key.inst ts)
  if (dst.facts.object.bind (·.dropKey)).any (fun k => k.inst ts != k) then dst.withObject none else dst

def Code.instKeys (ts : List Ty.Lean) (c : Code) : Code :=
  if ts.isEmpty then c else Code.map {
    bind := fun x t ct e k => .let x (t.instKeys ts) ct e k
    jp := fun j ps jc b k => .jp j (ps.map fun p => (p.1, p.2.instKeys ts)) jc b k } c

def Decl.keyArgs? (d : Decl) (tys : Std.HashMap Var Place.TL) (xs : List Operand) (expected : Option Ty.Lean) : Option (List Ty.Lean) :=
  let (ps, r) := d.keySig
  Ty.Lean.substitution? ps r (xs.map fun a => tys[a.var]?.map (·.key)) expected true

def Decl.wants (d : Decl) : Std.HashMap Var Ty := d.slotMap (·.want)

def Decl.hints (d : Decl) : Std.HashMap Var Ty := d.slotMap (·.hint)

def Decl.annotations (d : Decl) : Std.HashMap Var Place.Hint :=
  d.foldBinders (fun m x t => if t.hint.isSome then m.insertIfNew x t.annotation else m) {}

def Decl.addAnnotations (d : Decl) (hs : List (Var × Place.Hint)) : Decl :=
  if hs.isEmpty then d else
  let m : Std.HashMap Var Place.Hint := hs.foldl (fun m (x, t) => m.insertIfNew x t) {}
  d.mapTL fun x t => t.addHint (m.getD x .absent)

def Decl.inferWants (d : Decl) (hs : List (Var × Ty)) : Decl :=
  d.addAnnotations (hs.map fun (x, t) => (x, .inferred t))

def Decl.keepWants (d : Decl) (p : Var → Ty → Bool) : Decl := d.mapTL fun x t => t.keepHint (p x)

def Decl.putWants (d : Decl) (l : List (Var × Ty)) : Decl :=
  if l.isEmpty then d else
  let m : Std.HashMap Var Ty := l.foldl (fun m (x, t) => m.insertIfNew x t) {}
  d.mapTL fun x t => match m[x]? with | some h => t.annotate (.stated h) | none => t

def Decl.inferRet (d : Decl) (t : Ty) : Decl := { d with ret := d.ret.annotate (.inferred t) }

def Decl.clearWants (d : Decl) : Decl :=
  { d.mapTL (fun _ t => t.annotate .absent) with ret := d.ret.annotate .absent }

def Decl.sameWants (a b : Decl) : Bool :=
  let wa := a.wants
  let wb := b.wants
  wa.size == wb.size && wa.fold (fun ok x t => ok && wb[x]? == some t) true

def Decl.eraseTy (d : Decl) : Decl :=
  { d with formals := d.formals.map fun p => { p with tl := p.tl.eraseTy }, ret := d.ret.eraseTy, body := d.body.eraseTy, writes := d.writes.mapExpr (fun _ => Expr.eraseTy) }

def Decl.tabMax (d : Decl) : Nat :=
  let a := d.writes.sites.foldl (fun n x w => max n (max x w.target)) (d.resets.foldl max 0)
  let a := d.shapes.foldl (fun a e => max a e.1) a
  max a (d.releases.exclusive.maxKeyD 0)

def cFnSplit (s : String) : Option (String × List (String × String)) := do
  guard (s.all fun c => CText.idCharC c || " *,()".contains c)
  let words (t : String) : List String := ((t.replace "*" " * ").splitOn " ").filter (· != "")
  let glue (ws : List String) : String := (" ".intercalate ws).replace " *" "*"
  let [ret, rest] := s.splitOn "(" | none
  let [ps, ""] := rest.splitOn ")" | none
  let ret := glue (words ret)
  guard (!ret.isEmpty)
  let ws := words ps
  if ws.isEmpty || ws == ["void"] then return (ret, [])
  let params ← (ps.splitOn ",").mapM fun p => do
    let ws := words p
    guard (!ws.isEmpty)
    let last := ws.getLast!
    let ident := CText.isIdent last
    let types := ["void", "char", "short", "int", "long", "float", "double", "unsigned", "signed", "const"]
    if ws.length ≥ 2 && ident && !types.contains last then pure (glue ws.dropLast, last) else pure (glue ws, "")
  return (ret, params)

def cFnKey (s : String) : String :=
  match cFnSplit s with
  | some (r, ps) => s!"{r}({if ps.isEmpty then "void" else ", ".intercalate (ps.map (·.1))})"
  | none => s

structure CbLib where
  params : List (String × String)
  buf : Nat
  count : Nat
  factor : Nat
  deriving Repr, Inhabited

structure Callback where
  fn : Lean.Name
  sym : String
  lib : Option CbLib := none
  state : Option (Ty × Bool)
  args : List CArg
  ret : CRet
  rty : Ty
  lps : List ExtParam
  lret : Ty
  deriving Repr, Inhabited

inductive DropField where
  | any
  | ty (k : Ty.Lean)
  deriving Repr, Inhabited, BEq

structure DropCtor where
  cidx : Nat
  objs : List DropField
  bytes : Nat
  deriving Repr, Inhabited, BEq

structure DropTy where
  key : Ty.Lean
  ctors : List DropCtor
  deriving Repr, Inhabited, BEq

def pushArg? : Lean.Name → Option Nat
  | `Array.push => some 1
  | `FloatArray.push | `ByteArray.push => some 0
  | _ => none

structure TypeRow where
  key : Ty.Lean
  rep : Option (Option Ty) := none
  place : Option Place.LTy := none
  deriving Repr, Inhabited

inductive HeadSlot where
  | erased
  | obj (i : Nat)
  | usize (i : Nat)
  | scalar (width off : Nat) (ty : Option Ty)
  deriving Repr, Inhabited, BEq

structure HeadCtor where
  name : Lean.Name
  induct : Lean.Name := .anonymous
  numParams : Nat := 0
  cidx : Nat := 0
  slots : List HeadSlot := []
  fail : Option String := none
  fields : Option (List Ty.Lean) := none
  fieldsFail : Option String := none
  binders : Option (Lean.Name × List (String × Bool)) := none
  deriving Repr, Inhabited

structure HeadInd where
  toolchain : Bool := false
  numParams : Nat
  numIndices : Nat
  isRec : Bool
  impl : Bool
  ctors : List Lean.Name
  deriving Repr, Inhabited

structure TypeHead where
  name : Lean.Name
  inEnv : Bool := true
  impure : Option Ty := none
  trivial : Option (Lean.Name × Nat) := none
  trivialFail : Option String := none
  ind : Option HeadInd := none
  ctors : List HeadCtor := []
  recHolder : Option Lean.Name := none
  unboxed : Bool := false
  cAbi : Bool := false
  deriving Repr, Inhabited

structure ProgramData where
  decls : List Decl
  exts : List ExtFn := []
  flats : List FlatSig := []
  adts : List AdtInfo := []
  cstructs : List Ty := []
  callbacks : List Callback := []
  unboxed : List Ty.Key := []
  taken : List Lean.Name := []
  extAs : List (Lean.Name × Lean.Name) := []
  drops : List DropTy := []
  ldata : List Place.LData := []
  types : List TypeRow := []
  heads : List TypeHead := []
  keyData : List Ty.Data := []
  casts : List Lean.Name := []
  generated : List Lean.Name := []
  libraryRoots : List Lean.Name := []
  entry? : Option Lean.Name := none
  deriving Repr, Inhabited

def ProgramData.objectError? (p : ProgramData) : Option String := Id.run do
  let mut drops : Std.HashMap Ty.Lean DropTy := {}
  for d in p.drops do
    if drops.contains d.key then return some s!"duplicate drop type {d.key.render}"
    drops := drops.insert d.key d
  for d in p.drops do
    for c in d.ctors do
      for f in c.objs do
        if let .ty k := f then
          unless drops.contains k do return some s!"drop type {d.key.render} refers to missing {k.render}"
  let check (t : Place.TL) : Option String := Id.run do
    let some o := t.facts.object | return none
    unless t.lay == .obj do return some s!"object facts with layout {t.lay.show}"
    let some k := o.dropKey | return none
    let some dt := drops[k]? | return some s!"missing drop type {k.render}"
    if (k.mergeEvidence? t.key).isNone then return some s!"drop type {k.render} conflicts with {t.key.render}"
    if let some n := o.objs then
      if dt.ctors.any (·.objs.length != n) then return some s!"conflicting field count for {k.render}"
    return none
  return p.decls.findSome? fun d =>
    let result := (check d.ret).map fun why => s!"result of `{d.name}`: {why}"
    d.foldBinders (fun err x t => err <|> (check t).map fun why => s!"x_{x} of `{d.name}`: {why}") result

structure NameIndex {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) (rows : List α)
    (same : α → α → Bool := fun _ _ => false) where
  private mk ::
  private table : Thunk (Std.HashMap κ α × Option κ × Bool)

namespace NameIndex

variable {α κ : Type} [BEq κ] [Hashable κ] {key : α → κ} {rows : List α} {same : α → α → Bool}

def build (key : α → κ) (rows : List α) (same : α → α → Bool := fun _ _ => false) : NameIndex key rows same :=
  ⟨Thunk.mk fun _ => Id.run do
    let mut byName : Std.HashMap κ α := {}
    let mut duplicates : Std.HashSet κ := {}
    let mut clash := none
    let mut repeated := false
    for x in rows do
      let n := key x
      let (old, next) := byName.getThenInsertIfNew? n x
      byName := next
      if let some y := old then
        if same x y then repeated := true
        else
          duplicates := duplicates.insert n
          if clash.isNone then clash := some n
    return (duplicates.fold (·.erase ·) byName, clash, repeated)⟩

def unique (i : NameIndex key rows same) := i.table.get.1

def duplicate? (i : NameIndex key rows same) := i.table.get.2.1

def compact? (i : NameIndex key rows same) : Option (List α) := Id.run do
  if !i.table.get.2.2 || i.duplicate?.isSome then return none
  let mut seen : Std.HashSet κ := {}
  let mut out := #[]
  for x in rows do
    let (found, next) := seen.containsThenInsert (key x)
    seen := next
    if !found then out := out.push x
  return some out.toList

end NameIndex

structure Program extends ProgramData where
  index : NameIndex Decl.name decls := .build _ _
  dataIndex : NameIndex Ty.Data.head keyData := .build _ _
  extIndex : NameIndex ExtFn.name exts ExtFn.identical := .build _ _ _
  adtIndex : NameIndex AdtInfo.name adts AdtInfo.identical := .build _ _ _

instance : Inhabited Program := ⟨{ decls := [] }⟩

instance : Repr Program := ⟨fun p => reprPrec p.toProgramData⟩

def Program.declMap (p : Program) : Std.HashMap Lean.Name Decl := p.index.unique

def Program.extMap (p : Program) : Std.HashMap Lean.Name ExtFn := p.extIndex.unique

def Program.adtMap (p : Program) : Std.HashMap Ty.Key AdtInfo := p.adtIndex.unique

section

local instance : BEq Ty := ⟨Ty.sameStorage⟩

structure Place.ParamComponents where
  private mk ::
  private table : Thunk (Std.HashMap (Ty × Place.LTy) (Thunk Place.Components) ×
    Std.HashMap String Place.LData × Std.HashMap Ty.Key (Thunk Place.ComponentLayout))

def Program.paramComponents (p : Program) : Place.ParamComponents := ⟨Thunk.mk fun _ =>
  let data : Std.HashMap String Place.LData := p.ldata.foldl (fun m d => m.insertIfNew d.name d) {}
  let adts := p.adtMap.map fun _ a => Thunk.mk fun _ => Place.ComponentLayout.ofAdt a
  let index := Id.run do
    let mut index : Std.HashMap (Ty × Place.LTy) (Thunk Place.Components) := {}
    for d in p.decls do
      for q in d.formals do
        let t := q.tl
        if t.lay matches .obj | .adt _ | .struct .. then
          index := index.insertIfNew (t.lay, t.ty) (Thunk.mk fun _ => t.components data adts)
    return index
  (index, data, adts)⟩

def Place.ParamComponents.get (c : Place.ParamComponents) (t : Place.TL) : Place.Components :=
  let (index, data, adts) := c.table.get
  match index[(t.lay, t.ty)]? with
  | some cs => cs.get
  | none => t.components data adts

end

def Program.decl? (p : Program) (n : Lean.Name) : Option Decl := p.declMap[n]?

def Program.ext? (p : Program) (n : Lean.Name) : Option ExtFn := p.extMap[n]?

@[expose] def Program.adt? (p : Program) (n : Ty.Key) : Option AdtInfo := p.adtMap[n]?

def Program.withDecls (p : Program) (ds : List Decl) : Program :=
  { p with decls := ds, index := .build _ _ }

def Program.withExts (p : Program) (es : List ExtFn) : Program :=
  { p with exts := es, extIndex := .build _ _ _ }

def Program.withAdts (p : Program) (as : List AdtInfo) : Program :=
  { p with adts := as, adtIndex := .build _ _ _ }

private def Program.appendExts (p : Program) (es : List ExtFn) : Program :=
  if es.isEmpty then p else
  let added := NameIndex.build ExtFn.name es ExtFn.identical
  p.withExts (p.exts ++ added.compact?.getD es)

def Program.addExts (p : Program) (es : List ExtFn) : Program :=
  p.appendExts (es.filter fun e => !(p.ext? e.name).any (·.identical e))

def Program.addExtDefaults (p : Program) (es : List ExtFn) (use : Lean.Name → Bool := fun _ => true) : Program :=
  p.appendExts (es.filter fun e => !p.extMap.contains e.name && use e.name)

def Program.checked (p : Program) : Except String Program := do
  if let some n := p.index.duplicate? then throw s!"two declarations are named `{n}`"
  if let some n := p.dataIndex.duplicate? then throw s!"two data layouts are named `{n}`"
  if let some n := p.extIndex.duplicate? then throw s!"conflicting external entries for `{n}`"
  if let some n := p.adtIndex.duplicate? then throw s!"conflicting ADT layouts for `{n}`"
  let p := (p.extIndex.compact?.map p.withExts).getD p
  return (p.adtIndex.compact?.map p.withAdts).getD p

def Program.ofData (data : ProgramData) : Except String Program := do
  if let some why := data.objectError? then throw why
  Program.checked { toProgramData := data }

def declMap (ds : List Decl) : Std.HashMap Lean.Name Decl := (NameIndex.build Decl.name ds).unique

def extMap (es : List ExtFn) : Std.HashMap Lean.Name ExtFn := (NameIndex.build ExtFn.name es ExtFn.identical).unique

def adtMap (as : List AdtInfo) : Std.HashMap Ty.Key AdtInfo := (NameIndex.build AdtInfo.name as AdtInfo.identical).unique

def Program.mapDecls (p : Program) (f : Decl → Decl) : Program := p.withDecls (p.decls.map f)

def Program.callGraph (p : Program) : Graph Lean.Name := p.decls.foldl (fun g d => g.insert d.name d.body.callees) {}

@[inline] def Program.foldDeclsM {m : Type → Type} [Monad m] {σ : Type} (p : Program)
    (init : σ) (f : σ → Decl → m σ) : m σ := do
  let mut s := init
  for d in p.decls do
    s ← f s d
  return s

@[inline] def Program.mapDeclsM {m : Type → Type} [Monad m] (p : Program) (f : Decl → m Decl) : m Program := do
  return p.withDecls (← p.decls.mapM f)

@[inline] def Program.flatMapDeclsM {m : Type → Type} [Monad m] (p : Program) (f : Decl → m (List Decl)) : m Program := do
  return p.withDecls (← p.decls.flatMapM f)

@[inline] def Program.mapDeclsLogged {α : Type} (p : Program) (f : Decl → Decl × Array α) : Program × Array α :=
  let (log, out) := Id.run <| p.foldDeclsM (#[], #[]) fun (log, out) d =>
    let (d, events) := f d
    pure (log ++ events, out.push d)
  (p.withDecls out.toList, log)

abbrev Ty.Datas := Std.HashMap Lean.Name Ty.Data

def Ty.Data.index (ds : List Ty.Data) : Ty.Datas := (NameIndex.build Ty.Data.head ds).unique

def Ty.Datas.data? (D : Ty.Datas) (h : Lean.Name) (n : Nat) : Option Ty.Data := D[h]? <|> Ty.Data.product? h n

def Ty.Datas.ctors? (D : Ty.Datas) (k : Ty.Lean) : Option (List (List (Slot × Ty.Lean))) := do
  let (h, as) ← k.spine?
  let d ← D.data? h as.length
  if d.arity != as.length then none
  some (d.ctors.map (·.map fun (s, t) => (s, t.inst as)))

def Ty.Datas.field? (D : Ty.Datas) (k : Ty.Lean) (c i : Nat) : Option Ty.Lean :=
  (((D.ctors? k).bind (·[c]?)).bind (·[i]?)).map (·.2)

def Ty.Datas.slot? (D : Ty.Datas) (k : Ty.Lean) (c : Option Nat) (s : Slot) : Option Ty.Lean := do
  let (h, as) ← k.spine?
  let d ← D.data? h as.length
  guard (d.arity == as.length)
  let find (fs : List (Slot × Ty.Lean)) := (fs.find? (·.1.sameAt s)).map (·.2.inst as)
  match c with
  | some c => d.ctors[c]?.bind find
  | none =>
    match d.ctors.filterMap find with
    | t :: rest => if rest.all (· == t) then some t else none
    | [] => none

def Ty.Datas.keyAt (D : Ty.Datas) (key : Ty.Lean) (c : Option Nat) (s : Slot) (lay : Ty := .obj) : Option Ty.Lean :=
  D.slot? (lay.fieldOwner key) c s

def Ty.Datas.paramAt (D : Ty.Datas) (key : Ty.Lean) (c : Option Nat) (s : Slot) (lay : Ty := .obj) : Bool := Id.run do
  let some (h, as) := (lay.fieldOwner key).spine? | return false
  let some d := D.data? h as.length | return false
  let isVar (fs : List (Slot × Ty.Lean)) : Bool := (fs.find? (·.1.sameAt s)).any (·.2 matches .var _)
  match c with
  | some c => return (d.ctors[c]?).any isVar
  | none => return d.ctors.any isVar

def Ty.Datas.valueField? (D : Ty.Datas) (adts : Std.HashMap Ty.Key AdtInfo) (lay : Ty) (key : Ty.Lean)
    (c i : Nat) : Option Ty.Lean := do
  let r ← match lay with
    | .struct _ r => some r
    | .sum n => do
      let a ← adts[n]?
      guard a.byValue
      a.ctors[c]?
    | _ => catchall% none
  guard (r.cidx == c)
  let (s, _) ← r.fields[i]?
  match r.lean with
  | .array => key.elem?
  | .ctor _ => D.keyAt key (some c) s lay

def Program.datas (p : Program) : Ty.Datas := p.dataIndex.unique

def Program.passName (p : Program) (f : Lean.Name) : Lean.Name := (p.extAs.lookup f).getD f

def Decl.binders (d : Decl) : List (Var × Place.TL) := d.params ++ Code.binders d.body

def Decl.nats (d : Decl) : List Var := d.formals.filterMap fun p => if p.tl.facts.nat then some p.x else none

def Decl.ranges (d : Decl) : List Var := d.formals.filterMap fun p => if p.tl.facts.range then some p.x else none

def Decl.selems (d : Decl) : List Var := d.binders.filterMap fun (x, t) => if t.facts.selem then some x else none

def Decl.sscalars (d : Decl) : List Var := d.binders.filterMap fun (x, t) => if t.facts.sscalar then some x else none

def Decl.names (d : Decl) : List (Var × Lean.Name) :=
  (d.foldBinders (fun acc x t => match t.facts.name with | some n => acc.push (x, n) | none => acc) #[]).toList

def Decl.srcs (d : Decl) : List (Var × Src) :=
  (d.foldBinders (fun acc x t => match t.facts.src with | some s => acc.push (x, s) | none => acc) #[]).toList

end

end Hpl
