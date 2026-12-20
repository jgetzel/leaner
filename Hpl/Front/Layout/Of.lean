module

public import Hpl.Front.Import.Ty
import Hpl.Front.Rep
public import Hpl.Front.Layout.Memo
public import Hpl.Front.Import.Lty
public import Hpl.Base.Options
public import Hpl.Base.Target
public import Gear.Graph
public import Gear.Layout
public import Gear.Intern
public import Lean.Compiler.LCNF.MonoTypes
public import Hpl.Front.CatchAll
public import Hpl.Front.IR.Decl

public section

open Lean Compiler.LCNF

namespace Hpl.Layout

inductive RecordOrder where
  | declared
  | hpl
  deriving BEq, Hashable, Repr, Inhabited

structure Policy where
  flags : Options.LayoutPolicy := {}
  smallBytes : Nat := 64
  elemBytes : Nat := Ty.byValueMax
  cellBytes : Nat := Ty.byValueMax
  sumBytes : Nat := 64
  tagBytes : Nat := 8
  strideMin : Nat := 2
  strideMax : Nat := 8
  order : RecordOrder := .hpl
  maxNodes : Nat := 4096
  records : Bool := true
  arrays : Bool := true
  cells : Bool := true
  deriving BEq, Repr, Inhabited

def Policy.lean : Policy :=
  { flags := { int := false, sum := false, cellStruct := false, recField := false, sumProd := false, stride := false },
    records := false, arrays := false, cells := false }

def Policy.digest (p : Policy) : UInt64 := hash (toString (repr p))

structure Decls where
  ty : Lean.Expr → Option (Option Ty)
  trivial : Name → Option (Except String (Option (Name × Nat)))
  ind : Name → Option (Option HeadInd)
  ctor : Name → Option (Except String HeadCtor)
  fields : Lean.Expr → Name → Option (Except String (Option (Array Lean.Expr)))
  binders : Name → Option (Option (Name × List (String × Bool)))
  recHolder : Name → Option (Option Name)
  params : Name → Option (Option (List Bool))
  unboxed : Name → Bool
  cAbi : Name → Bool

def _root_.Hpl.HeadSlot.of (info : CtorInfo) (fi : CtorFieldInfo) : HeadSlot :=
  match Import.ctorSlot info fi with
  | none => .erased
  | some (.obj i) => .obj i
  | some (.usize i) => .usize i
  | some (.scalar w off t) => .scalar w off t

def _root_.Hpl.HeadSlot.slot? : HeadSlot → Option (Slot.Of (Option Ty))
  | .erased => none
  | .obj i => some (.obj i)
  | .usize i => some (.usize i)
  | .scalar w off t => some (.scalar w off t)

def _root_.Hpl.HeadCtor.ofLayout (c : Name) (l : CtorLayout) : HeadCtor :=
  { name := c, cidx := l.ctorInfo.cidx, slots := l.fieldInfo.toList.map (HeadSlot.of l.ctorInfo) }

def _root_.Hpl.HeadInd.of (iv : InductiveVal) (impl toolchain : Bool) : HeadInd :=
  { numParams := iv.numParams, numIndices := iv.numIndices, isRec := iv.isRec, impl, toolchain, ctors := iv.ctors }

def _root_.Hpl.HeadInd.fieldOwner? (iv : HeadInd) (t : Lean.Expr) : Option Lean.Expr := do
  guard (!iv.impl && t.getAppNumArgs == iv.numParams + iv.numIndices)
  return if iv.numIndices == 0 then t else mkAppN t.getAppFn (t.getAppArgs.take iv.numParams)

def _root_.Hpl.HeadInd.storageOwner (iv : HeadInd) (owner : Lean.Expr) : Lean.Expr :=
  if iv.numIndices == 0 then owner else mkAppN owner (Array.replicate iv.numIndices anyExpr)

def Decls.ofFacts (f : Import.Layout.Facts) (unboxed cAbi : Name → Bool) : Decls where
  ty t := f.tys[t]?
  trivial c := (f.trivial[c]?).map fun
    | .ok i => .ok (i.map fun i => (i.ctorName, i.fieldIdx))
    | .error _ => .error s!"no impure structure for {c}"
  ind c := (f.inds[c]?).map (·.map fun d => HeadInd.of d.iv d.impl d.toolchain)
  ctor c := (f.ctors[c]?).map fun
    | .ok l => .ok (HeadCtor.ofLayout c l)
    | .error _ => .error s!"no constructor layout for {c}"
  fields t c := (f.fields[(t, c)]?).map fun
    | .ok fs => .ok fs
    | .error _ => .error s!"no field types for {c} at {t}"
  binders c := f.binders[c]?
  recHolder c := f.recHolders[c]?
  params c := f.params[c]?
  unboxed := unboxed
  cAbi := cAbi

def placeholder (i : Nat) : Lean.Expr := .fvar ⟨.num `_hpl_ph i⟩

def _root_.Hpl.Ty.Lean.isParam : Ty.Lean → Bool
  | .var _ => true
  | .mdata _ t => t.isParam
  | _ => catchall% false

mutual
def template? : Ty.Lean → Option Lean.Expr
  | .app h us as => (templates? as).map fun es => Lean.mkAppN (.const h (us.map Lean.Level.ofNat)) es.toArray
  | .nat n => some (.lit (.natVal n))
  | .arrow d c => do some (.forallE `a (← template? d) (← template? c) .default)
  | .var i => some (placeholder i)
  | .mdata _ t => template? t
  | .other _ | .sized .. | .bounded .. => none
def templates? : List Ty.Lean → Option (List Lean.Expr)
  | [] => some []
  | t :: ts => do some ((← template? t) :: (← templates? ts))
end

def instantiate (args : Array Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .fvar ⟨.num `_hpl_ph i⟩ => args[i]?
    | _ => none

def tyIn (H : Std.HashMap Name TypeHead) (F : Lean.Expr → Name → Option (Except String (Option (Array Lean.Expr)))) :
    Nat → Lean.Expr → Option (Option Ty)
  | 0, _ => some none
  | _ + 1, .const ``Bool [] => some (some .bool)
  | n + 1, .mdata _ b => tyIn H F n b
  | _ + 1, .forallE .. => some (some .obj)
  | n + 1, t@(.const ..) | n + 1, t@(.app ..) =>
    match t.getAppFn with
    | .const c _ =>
      match H[c]? with
      | none => none
      | some h =>
        if h.trivialFail.isSome then some none else
        match h.trivial with
        | none => some h.impure
        | some (tc, ti) =>
          match F t tc with
          | none => none
          | some (.ok (some fs)) => match fs[ti]? with
            | some f => tyIn H F n f
            | none => some none
          | some _ => some none
    | _ => some none
  | _ + 1, _ => some none

def Decls.ofHeads (hs : List TypeHead) : Decls :=
  let H : Std.HashMap Name TypeHead := hs.foldl (fun m h => m.insert h.name h) {}
  let C : Std.HashMap Name HeadCtor := hs.foldl (fun m h => h.ctors.foldl (fun m k => m.insert k.name k) m) {}
  let T : Std.HashMap Name (Array Lean.Expr) := C.fold (fun m n k => match k.fields.bind templates? with
    | some es => m.insert n es.toArray
    | none => m) {}
  let F (t : Lean.Expr) (c : Name) : Option (Except String (Option (Array Lean.Expr))) := (C[c]?).map fun k =>
    match k.fieldsFail with
    | some m => .error m
    | none =>
      let args := t.getAppArgs
      if t.getAppFn.constName? == some k.induct && args.size == k.numParams then .ok ((T[c]?).map (·.map (instantiate args)))
      else .ok none
  { ty := tyIn H F 64
    trivial := fun c => (H[c]?).map fun h => match h.trivialFail with
      | some m => .error m
      | none => .ok h.trivial
    ind := fun c => (H[c]?).map (·.ind)
    ctor := fun c => (C[c]?).map fun k => match k.fail with
      | some m => .error m
      | none => .ok k
    fields := F
    binders := fun c => (C[c]?).map (·.binders)
    recHolder := fun c => (H[c]?).map (·.recHolder)
    params := fun c => (C[c]?).map fun k => k.fields.map (·.map Ty.Lean.isParam)
    unboxed := fun c => (H[c]?).any (·.unboxed)
    cAbi := fun c => (H[c]?).any (·.cAbi) }

inductive Err where
  | need (q : Import.Layout.Query)
  | fail (msg : String)

structure Ctx where
  tgt : Gear.Layout.Data
  pol : Policy
  decls : Decls

abbrev OfM := ReaderT Ctx (ExceptT Err (StateM OfState))

def OfM.runIn (x : OfM α) (cx : Ctx) (s : OfState) : Except Err α × OfState :=
  ((x.run cx).run).run s

namespace Of

def keyOf? (t : Lean.Expr) : Option Ty.Key :=
  (Import.leanTypeOf? t).bind fun lt => if lt.render == toString t then some (.lean lt) else none

def need {α : Type} (q : Import.Layout.Query) : Option α → OfM α
  | some a => pure a
  | none => throw (.need q)

def ok {α : Type} (what : String) : Except String α → OfM α
  | .ok a => pure a
  | .error _ => throw (.fail what)

def tyOf (t : Lean.Expr) : OfM (Option Ty) := do
  if t.isAppOf Ty.productHead then return some .obj
  need (.ty t) ((← read).decls.ty t)

def trivialOf (c : Name) : OfM (Option (Name × Nat)) := do
  if c == Ty.productHead then return none
  ok s!"no impure structure for {c}" (← need (.trivial c) ((← read).decls.trivial c))

def indOf (t : Lean.Expr) (c : Name) : OfM (Option HeadInd) := do
  if c == Ty.productHead then
    return some { numParams := t.getAppNumArgs, numIndices := 0, isRec := false, impl := false, ctors := [Ty.productCtor] }
  need (.ind c) ((← read).decls.ind c)

def ctorOf (t : Lean.Expr) (c : Name) : OfM HeadCtor := do
  if c == Ty.productCtor then
    return { name := c, induct := Ty.productHead, numParams := t.getAppNumArgs, slots := (List.range t.getAppNumArgs).map .obj }
  ok s!"no constructor layout for {c}" (← need (.ctor c) ((← read).decls.ctor c))

def fieldsOf (t : Lean.Expr) (c : Name) : OfM (Option (Array Lean.Expr)) := do
  if c == Ty.productCtor then return some t.getAppArgs
  ok s!"no field types for {c} at {t}" (← need (.fields t c) ((← read).decls.fields t c))

def bindersOf (c : Name) : OfM (Option (Name × List (String × Bool))) := do
  if c == Ty.productCtor then return none
  need (.binders c) ((← read).decls.binders c)

def recHolderOf (c : Name) : OfM (Option Name) := do
  if c == Ty.productHead then return none
  need (.recHolder c) ((← read).decls.recHolder c)

def paramsOf (t : Lean.Expr) (c : Name) : OfM (Array Bool) := do
  if c == Ty.productCtor then return Array.replicate t.getAppNumArgs true
  return ((← need (.params c) ((← read).decls.params c)).getD []).toArray

def paramSlots (ps : Array Bool) (slots : List HeadSlot) : List Nat :=
  (slots.zip (List.range slots.length)).filterMap fun (s, j) => match s with
    | .obj i => if ps[j]?.getD false then some i else none
    | .erased | .usize _ | .scalar .. => none

def orFail {α : Type} (x : OfM α) (h : String → OfM α) : OfM α :=
  tryCatch x fun
    | .need q => throw (.need q)
    | .fail m => h m

private def uniformField (t : Lean.Expr) : OfM Bool := do
  let mut pending := [t]
  while let v :: rest := pending do
    pending := rest
    let v := v.consumeMData
    if v.isAny || v.isErased || v.isVoid then return false
    if v.isForall then continue
    if v.isFVar then continue
    let .const n _ := v.getAppFn | return false
    if v.isConst then continue
    let some iv ← indOf v n | return false
    let some owner := iv.fieldOwner? v | return false
    pending := owner.getAppArgs.toList ++ pending
  return true

private def uniformCells (iv : HeadInd) (owner : Lean.Expr) : OfM Bool := do
  let template := mkAppN owner.getAppFn ((Array.range iv.numParams).map placeholder)
  for ctor in iv.ctors, tag in [:iv.ctors.length] do
    let l ← ctorOf owner ctor
    let some fs ← fieldsOf template ctor | return false
    unless l.cidx == tag && l.slots.length == fs.size do return false
    for slot in l.slots, ft in fs do
      if let .obj _ := slot then
        unless ← uniformField ft do return false
  return true

def children (t : Lean.Expr) : OfM (List Lean.Expr) := orFail (go t) fun _ => pure []
where
  go (t : Lean.Expr) : OfM (List Lean.Expr) := do
    let some ty ← tyOf t | return []
    if ty != .obj then return []
    let .const c _ := t.getAppFn | return []
    let args := t.getAppArgs
    if c == ``Array then return args.toList.take 1
    if Import.opaqueTypes.contains c then return []
    if let some (tc, ti) ← trivialOf c then
      let some fs ← fieldsOf t tc | return []
      return fs[ti]?.toList
    let some ind ← indOf t c | return []
    let some owner := ind.fieldOwner? t | return []
    if ind.numIndices != 0 then
      unless (← read).pol.cells do return []
      let storage := ind.storageOwner owner
      if storage != t then return [storage]
      unless ← uniformCells ind owner do return []
    let mut out := #[]
    for ctor in ind.ctors do
      let l ← ctorOf t ctor
      let some fs ← fieldsOf owner ctor | continue
      unless fs.size == l.slots.length do continue
      for (fi, ft) in l.slots.toArray.zip fs do
        if fi.slot?.isSome then out := out.push ft
    return out.toList

def explore (root : Lean.Expr) : OfM (Gear.Intern Lean.Expr × Gear.Graph Nat) := do
  let lim := (← read).pol.maxNodes
  let memo := (← get).entries
  let mut ids : Gear.Intern Lean.Expr := (Gear.Intern.ofList [root])
  let mut g : Gear.Graph Nat := {}
  let mut i := 0
  while h : i < ids.vals.size do
    let t := ids.vals[i]
    if ids.size > lim then throw (.fail s!"the types reachable from {root} number more than {lim}")
    let mut succ := #[]
    for c in ← children t do
      if memo.contains c then continue
      let (j, ids') := ids.intern c
      ids := ids'
      succ := succ.push j
    g := g.insert i succ.toList
    i := i + 1
  return (ids, g)

def entryOf (t : Lean.Expr) : OfM Entry := do
  match (← get).entries[t]? with
  | some e => pure e
  | none => throw (.fail s!"internal: no layout yet for {t}")

def sizeOf? (t : Ty) : OfM (Option (Nat × Nat)) := do
  return t.layoutOn? (← read).tgt (← get).adts

def strideRule (st : Ty) : OfM Bool := do
  let p := (← read).pol
  let n := st.leaves.length
  return p.flags.stride && st.strided && p.strideMin ≤ n && n ≤ p.strideMax

def elemInline (et : Ty) : OfM Bool := do
  let p := (← read).pol
  let adts := (← get).adts
  return ((← sizeOf? et).any (·.1 < p.elemBytes) && !et.holdsRef adts) || (← strideRule et)

def cellInline (s : Ty) : OfM Bool := do
  let p := (← read).pol
  return !s.leaves.any (· matches .sum _) && (← sizeOf? s).any (·.1 < p.cellBytes) && p.flags.cellStruct

def cAbi? (b : Option (Name × List (String × Bool))) (kept : List Nat) : OfM (Option CAbi) := do
  let some (induct, ms) := b | return none
  unless (← read).decls.cAbi induct do return none
  return some { name := induct, members := kept.map fun k => ms[k]?.getD (s!"#{k}", false) }

def fieldTy (ft : Lean.Expr) (fuel : Nat) : OfM (Option Ty) := do
  let pt ← if (← read).pol.flags.sumProd then prodOf? ft fuel else pure none
  if let some t := pt then return some t
  if let some t := (← entryOf ft).lay then return some t
  if (← tyOf ft) == some .obj then return some .obj
  return none
where
  prodOf? (t : Lean.Expr) (fuel : Nat) : OfM (Option Ty) := do
    match fuel with
    | 0 => pure none
    | fuel + 1 =>
      let .const c _ := t.getAppFn | return none
      unless Ty.isProduct c do return none
      let some ind ← indOf t c | return none
      let [ctor] := ind.ctors | return none
      structOf ctor t true fuel
  termination_by (fuel, 0)
  structOf (ctor : Name) (t : Lean.Expr) (deep : Bool) (fuel : Nat) : OfM (Option Ty) := do
    let l ← ctorOf t ctor
    let some fieldTys ← fieldsOf t ctor | return none
    unless fieldTys.size == l.slots.length do return none
    let mut fs := #[]
    let mut kept := #[]
    for ((fi, ft), j) in (l.slots.toArray.zip fieldTys).zipIdx do
      let some loc := fi.slot? | continue
      let pt ← if deep then prodOf? ft fuel else pure none
      let fty ← match pt with
        | some t => pure t
        | none => match (← entryOf ft).lay with
          | some t => pure t
          | none => if (← tyOf ft) == some .obj then pure Ty.obj else return none
      match fty, loc with
      | .adt _, _ => return none
      | .obj, .obj _ | .arr _, .obj _ | .int, .obj _ | .struct .., .obj _ => pure ()
      | .obj, _ | .arr _, _ | .int, _ | .struct .., _ => return none
      | .bool, _ | .u8, _ | .u16, _ | .u32, _ | .u64, _ | .usize, _ | .f64, _ | .f32, _ | .sum _, _ | .u128, _ => pure ()
      fs := fs.push (loc.withTy fty, fty)
      kept := kept.push j
    if fs.isEmpty then return none
    let some k := keyOf? t | return none
    let abi ← cAbi? (← bindersOf ctor) kept.toList
    let params := paramSlots (← paramsOf t ctor) l.slots
    let r := if abi.isSome || (← read).pol.order == .declared then Layout.structRec l.cidx fs.toList abi params else Layout.hplRec l.cidx fs.toList params
    return some (.struct k r)
  termination_by (fuel, 1)

def structOf (ctor : Name) (t : Lean.Expr) : OfM (Option Ty) := do
  fieldTy.structOf ctor t (← read).pol.flags.sumProd (← read).pol.maxNodes

def tuple (t : Lean.Expr) : OfM (Option Ty) := do
  let .const c _ := t.getAppFn | return none
  let some iv ← indOf t c | return none
  let [ctor] := iv.ctors | return none
  structOf ctor t

def byValue (c : Name) (st : Ty) : OfM Bool := do
  let cx ← read
  let p := cx.pol
  let small := (← sizeOf? st).all (·.1 ≤ p.smallBytes) || Ty.isProduct c || cx.decls.unboxed c || cx.decls.cAbi c
  return !st.holds || small || (← strideRule st)

def register (a : AdtInfo) : OfM Unit := modify (·.register a)

private def toolchainHeads (heads : List Name) : OfM Bool := do
  let ds := (← read).decls
  for n in heads do
    if n == ``lcAny || n == ``lcErased || n == ``lcVoid then continue
    unless (← need (.ind n) (ds.ind n)).any (·.toolchain) do return false
    if ds.unboxed n || ds.cAbi n then return false
  return true

private def toolchainArguments (k : Ty.Key) : OfM Bool := do
  let .lean (.app _ _ args) := k | return false
  toolchainHeads (Ty.Lean.headsOf args)

private def sharedArrayField (c : Name) (iv : HeadInd) (k : Ty.Key) (rs : List Rec) : OfM Bool := do
  let cx ← read
  unless cx.pol.flags.toolchainLayout == .sharedLean && iv.toolchain &&
      !cx.decls.unboxed c && !cx.decls.cAbi c do return false
  for ctor in iv.ctors, r in rs do
    unless r.fields.any fun (_, t) => (t matches .arr _) && Ty.leg {} false t == .image do continue
    let raw ← ctorOf (mkConst c) ctor
    let some fields := raw.fields | continue
    for slot in raw.slots, field in fields do
      let .obj i := slot | continue
      let some t@(.arr _) := r.fields.lookup (.obj i) | continue
      unless Ty.leg {} false t == .image && (Ty.Lean.varsTo [] field).isEmpty do continue
      if (Ty.Lean.headsTo [] field).any fun n => cx.decls.unboxed n || cx.decls.cAbi n then continue
      return ← toolchainArguments k
  return false

def sumOf (c : Name) (iv : HeadInd) (t : Lean.Expr) : OfM (Except SumWhy Ty) := do
  let some k := keyOf? t | return .error (.unavailable "no key")
  if let some a := (← get).adts[k]? then return if a.byValue then .ok (.sum k) else .error (.unavailable "")
  if iv.ctors.length < 2 then return .error (.unavailable "one constructor")
  let p := (← read).pol
  let mut raw : Array (Array Lean.Expr) := #[]
  let mut cells : Array (Nat × Array Slot × List Nat) := #[]
  for ctor in iv.ctors do
    let l ← ctorOf t ctor
    let slots := l.slots.toArray
    cells := cells.push (l.cidx, slots.filterMap (fun fi => fi.slot?.map (·.fill .u64)), paramSlots (← paramsOf t ctor) l.slots)
    let some fieldTys ← fieldsOf t ctor | return .error (.unavailable "no field types")
    unless fieldTys.size == slots.size do return .error (.unavailable "field count")
    raw := raw.push ((slots.zip fieldTys).filterMap fun (fi, ft) => match fi with | .erased => none | _ => some ft)
  if raw.all (·.isEmpty) then return .error (.unavailable "no fields")
  if p.flags.recField then if let some r ← recHolderOf c then return .error (.recField r)
  let mut ctors : Array (List Ty) := #[]
  let mut width := 0
  for fts in raw do
    let mut fs := #[]
    let mut ls := #[]
    for ft in fts do
      let some fty ← fieldTy ft p.maxNodes | return .error .anyField
      let some sa ← sizeOf? fty | return .error .unknownField
      ls := ls.push sa
      fs := fs.push fty
    width := max width (Gear.Layout.pack (ls.toList.map Gear.Layout.Field.scalar)).2.1
    ctors := ctors.push fs.toList
  let adts := (← get).adts
  if p.tagBytes + width > p.sumBytes && !ctors.any (·.any (·.holdsArr adts)) then return .error (.size (p.tagBytes + width) p.sumBytes)
  let acs := (cells.zip ctors).toList.map fun ((cidx, slots, ps), fs) => Layout.leanRec cidx (slots.toList.zip fs) ps
  if ← sharedArrayField c iv k acs then return .error (.unavailable "shared array field")
  register { name := k, ctors := acs, deep := false, byValue := true }
  return .ok (.sum k)

def worth (k : Ty.Key) (oty : Ty) : Bool :=
  oty != .obj && oty != .int && oty != .adt k && oty != .arr (.adt k) && !(oty matches .bool | .u8 | .u16 | .u32)

def deepLeaf (k : Ty.Key) : Ty → OfM Bool
  | .arr _ => pure true
  | .adt n => do return n == k || ((← get).adts[n]?.any (·.deep))
  | _ => catchall% pure false

private def recursiveField (iv : HeadInd) (owner ft : Lean.Expr) : Bool :=
  if iv.numIndices == 0 then ft == owner else iv.fieldOwner? ft == some owner

def objOty (iv : HeadInd) (owner : Lean.Expr) (k : Ty.Key) (inScc : Lean.Expr → Bool) (ft : Lean.Expr) : OfM Ty := do
  if recursiveField iv owner ft then return Ty.adt k
  if ft.isAppOfArity ``Array 1 && recursiveField iv owner ft.appArg! then return Ty.arr (.adt k)
  if inScc ft then return Ty.obj
  match (← entryOf ft).lay with
  | some s@(.bool) | some s@(.u8) | some s@(.u16) | some s@(.u32) | some s@(.u64) | some s@(.usize)
  | some s@(.f64) | some s@(.f32) | some s@(.arr _) | some s@(.adt _) | some s@(.int) => pure s
  | some s@(.struct ..) => pure (if ← cellInline s then s else .obj)
  | some (.obj) | some (.sum _) | some (.u128) | none => pure .obj

def slotTy (inScc : Lean.Expr → Bool) (ft : Lean.Expr) : OfM Ty := do
  if inScc ft then return .obj
  match (← entryOf ft).lay with
  | some t@(.adt _) | some t@(.arr _) => pure t
  | _ => pure .obj

private def pointerOnly (iv : HeadInd) (t ti : Lean.Expr)
    (pointer : Nat → Bool → Lean.Expr → OfM Bool) : OfM Bool := do
  let some owner := iv.fieldOwner? t | return false
  let some other := iv.fieldOwner? ti | return false
  let bothSelf (f g : Lean.Expr) := recursiveField iv owner f && recursiveField iv other g
  let selfAt (f g : Lean.Expr) := bothSelf f g ||
    (f.isAppOfArity ``Array 1 && g.isAppOfArity ``Array 1 && bothSelf f.appArg! g.appArg!)
  for ctor in iv.ctors do
    let l ← ctorOf t ctor
    let some fs ← fieldsOf owner ctor | return false
    let some gs ← fieldsOf other ctor | return false
    unless fs.size == l.slots.length && gs.size == fs.size do return false
    let ps ← paramsOf t ctor
    for (((fi, f), g), j) in ((l.slots.toArray.zip fs).zip gs).zipIdx do
      if fi.slot?.isNone || f == g || selfAt f g then continue
      let .obj i := fi | return false
      unless g.isConstOf ``lcAny && (← pointer i (ps[j]?.getD false) f) do return false
  return true

def cellType (iv : HeadInd) (t : Lean.Expr) (self : Ty.Key) (inScc : Lean.Expr → Bool) : OfM Lean.Expr := do
  let some owner := iv.fieldOwner? t | return t
  let pointer : Nat → Bool → Lean.Expr → OfM Bool := fun _ param f => do
    return (← if param then slotTy inScc f else objOty iv owner self inScc f) == .obj
  let args := t.getAppArgs
  let mut out := args
  for (a, i) in args.zipIdx do
    if a.isConstOf ``lcAny || a.isConstOf ``lcErased then continue
    if ← pointerOnly iv t (mkAppN t.getAppFn (args.set! i anyExpr)) pointer then out := out.set! i anyExpr
  return mkAppN t.getAppFn out

private def sharedArrayElement (t : Lean.Expr) (key : Ty.Key) (r : Rec) : OfM Bool := do
  let some k@(.lean (.app c _ args)) := keyOf? t | return false
  let some iv ← indOf t c | return false
  unless iv.toolchain do return false
  if k != key then return ← toolchainArguments k
  let pointer : Nat → Bool → Lean.Expr → OfM Bool := fun i param _ =>
    pure (param && r.paramAt (.obj i) && r.fields.lookup (.obj i) == some .obj)
  let actual := t.getAppArgs
  let mut heads := []
  for arg in args, i in [:actual.size] do
    if let .app n _ (_ :: _) := arg then
      if ← pointerOnly iv t (mkAppN t.getAppFn (actual.set! i anyExpr)) pointer then
        heads := n :: heads
        continue
    heads := arg.headsTo heads
  toolchainHeads heads

private def cellInfo? (iv : HeadInd) (t owner : Lean.Expr) (k : Ty.Key)
    (inScc : Lean.Expr → Bool) (inlineParams : Bool) : OfM (Option AdtInfo) := do
  let mut ctors := #[]
  let mut isWorth := false
  let mut deep := false
  for ctor in iv.ctors do
    let l ← ctorOf t ctor
    let some fieldTys ← fieldsOf owner ctor | return none
    unless fieldTys.size == l.slots.length do return none
    let mut fs : Array (Slot × Ty) := #[]
    let ps ← paramsOf t ctor
    for ((fi, ft), j) in (l.slots.toArray.zip fieldTys).zipIdx do
      match fi.slot? with
      | none => continue
      | some (.obj i) =>
        let oty ← if !inlineParams && ps[j]?.getD false then slotTy inScc ft else objOty iv owner k inScc ft
        if worth k oty then isWorth := true
        if ← oty.leaves.anyM (deepLeaf k) then deep := true
        fs := fs.push (.obj i, oty)
      | some (.usize i) => fs := fs.push (.usize i, .usize)
      | some (.scalar w off st?) =>
        let some st := st? | return none
        fs := fs.push (.scalar w off st, st)
    ctors := ctors.push (Layout.hplRec l.cidx fs.toList (paramSlots ps l.slots))
  unless isWorth do return none
  let a : AdtInfo := { name := k, ctors := ctors.toList, deep }
  unless iv.toolchain && iv.numIndices == 0 do return some a
  let some c := t.getAppFn.constName? | return some a
  let cx ← read
  if cx.decls.unboxed c || cx.decls.cAbi c then return some a
  match cx.pol.flags.toolchainLayout with
  | .native => pure ()
  | .linkedLean =>
    if iv.numParams == 0 && deep && !iv.isRec then
      if let [r] := a.ctors then
        if Rep.imageCostOf (← get).adts (.struct k r) == .walk then return none
  | .sharedLean =>
    if a.leanEdges.isNone && (iv.numParams == 0 || !inlineParams) then
      if ← toolchainArguments k then return none
  return some a

def adtOf (iv : HeadInd) (t : Lean.Expr) (inScc : Lean.Expr → Bool) (inlineParams := false) : OfM (Option Ty) := do
  let some owner := iv.fieldOwner? t | return none
  let some self := keyOf? t | return none
  let some k ← if inlineParams then pure (some self) else keyOf? <$> cellType iv t self inScc | return none
  if let some a := (← get).adts[k]? then return if a.byValue then none else some (.adt a.name)
  let some a ← cellInfo? iv t owner k inScc inlineParams | return none
  register a
  return some (.adt k)

def node (cyc : Bool) (inScc : Lean.Expr → Bool) (t : Lean.Expr) : OfM Entry := orFail (go t) fun m => pure { lay := none, why := m, scc := cyc }
where
  go (t : Lean.Expr) : OfM Entry := do
    let some ty ← tyOf t | return { lay := none, why := "no impure type" }
    if ty != .obj then return { lay := some ty }
    let .const c _ := t.getAppFn | return { lay := none, why := "not a constant application" }
    let args := t.getAppArgs
    let p := (← read).pol
    if c == ``Array then
      let [e] := args.toList | return { lay := none, why := "array arity" }
      let ds := (← read).decls
      let annotated := match e.getAppFn with
        | .const ec _ => ds.unboxed ec || ds.cAbi ec
        | _ => catchall% false
      let et ← entryOf e
      match et.lay with
        | some et@(.u8) | some et@(.u16) | some et@(.u32) | some et@(.u64) | some et@(.usize) | some et@(.f64)
        | some et@(.f32) | some et@(.adt _) | some et@(.int) | some et@(.arr _) =>
          return if p.arrays || (p.records && annotated) then { lay := some (.arr et) } else { lay := none }
        | some et@(.struct k r) =>
          unless p.arrays || p.records do return { lay := none }
          unless ← elemInline et do return { lay := none, why := "element not inline" }
          if p.flags.toolchainLayout != .native && !annotated && et.strided then
            if ← sharedArrayElement e k r then return { lay := none, why := "shared toolchain slots" }
          return { lay := some (.arr et) }
        | some (.bool) | some (.obj) | some (.sum _) | some (.u128) | none => return { lay := none }
    if c == ``Int then return if p.flags.int then { lay := some .int } else { lay := none, why := "int off" }
    if Import.opaqueTypes.contains c then return { lay := none }
    if let some (tc, ti) ← trivialOf c then
      let some fs ← fieldsOf t tc | return { lay := none, why := "no field types" }
      let some f := fs[ti]? | return { lay := none, why := "trivial field" }
      return { (← entryOf f) with scc := cyc, sum? := none }
    let some iv ← indOf t c | return { lay := none, why := "not an inductive" }
    let some owner := iv.fieldOwner? t | return { lay := none, why := "partial or implemented_by" }
    if iv.numIndices != 0 then
      unless p.cells do return { lay := none }
      let storage := iv.storageOwner owner
      if storage != t then return ← entryOf storage
      unless ← uniformCells iv owner do return { lay := none, why := "dependent fields" }
      return { lay := ← adtOf iv t inScc, scc := cyc }
    let mut stride := false
    if let [ctor] := iv.ctors then
      if p.records && !iv.isRec && !cyc then
        if let some st@(.struct k r) ← structOf ctor t then
          unless ← sharedArrayField c iv k [r] do
            stride ← strideRule st
            if ← byValue c st then return { lay := some st, stride }
    let mut why := if cyc then "recursive" else ""
    let mut unknown := false
    let mut sum? : Option SumDecision := none
    if p.flags.sum then
      if cyc || iv.isRec then
        if iv.ctors.length ≥ 2 then sum? := some (.kept .recursive)
      else
        match ← sumOf c iv t with
        | .ok r => return { lay := some r, stride, sum? := some .byValue }
        | .error w =>
          match w with
          | .unavailable m => why := m
          | _ =>
            sum? := some (.kept w)
            unknown := w matches .unknownField
    match ← (if p.cells then adtOf iv t inScc else pure none) with
    | some r => return { lay := some r, stride, unknown, scc := cyc, sum? }
    | none =>
      if let some (.kept w) := sum? then why := w.text
      return { lay := none, why, stride, unknown, scc := cyc, sum? }

def derived (t : Lean.Expr) : OfM Bool := do
  let .const c _ := t.getAppFn | return false
  if c == ``Array then return true
  if (← orFail (trivialOf c) fun _ => pure none).isSome then return true
  let some iv ← indOf t c | return false
  return (iv.fieldOwner? t).any fun owner => iv.storageOwner owner != t

def record (t : Lean.Expr) (e : Entry) : OfM Unit := modify fun m => { m with entries := m.entries.insert t e }

private def linkCells (owners : Array Lean.Expr) : OfM Unit := do
  let mut cells : Std.HashMap Ty.Key AdtInfo := {}
  for t in owners do
    let some (.adt k) := (← entryOf t).lay | return
    if cells.contains k then return
    let .const c _ := t.getAppFn | return
    let some iv ← indOf t c | return
    let some owner := iv.fieldOwner? t | return
    let some self := keyOf? t | return
    unless keyOf? (← cellType iv t self (fun _ => false)) == some k do return
    let some a ← cellInfo? iv t owner k (fun _ => false) false | return
    cells := cells.insert k { a with deep := true }
  for (_, a) in cells do register a

def component (ids : Gear.Intern Lean.Expr) (g : Gear.Graph Nat) (members : List Nat) : OfM Unit := do
  let cyc := Gear.Graph.cyclic g members
  let comp := members.filterMap ids.get?
  let inScc (u : Lean.Expr) := cyc && (ids.find? u).any members.contains
  let mut rest := #[]
  let mut owners := #[]
  for t in comp do
    if cyc && (← derived t) then rest := rest.push t
    else
      record t (← node cyc inScc t)
      if cyc then owners := owners.push t
  for _ in [:rest.size + 1] do
    let mut later := #[]
    for t in rest do
      let ready ← (← children t).allM fun u => return (← get).entries.contains u
      if ready then record t (← node cyc inScc t) else later := later.push t
    rest := later
  for t in rest do record t { lay := none, why := "recursive wrapper", scc := true }
  if owners.size > 1 then
    if ← comp.allM fun t => return (← entryOf t).lay.isSome then linkCells owners

def queryWithNew (t : Lean.Expr) : OfM (Entry × Array Lean.Expr) := do
  if let some e := (← get).entries[t]? then return (e, #[])
  let (ids, g) ← explore t
  for comp in Gear.Graph.sccs g ((List.range ids.size).filter g.contains) do component ids g comp
  return (← entryOf t, ids.vals)

def query (t : Lean.Expr) : OfM Entry := Prod.fst <$> queryWithNew t

end Of

def layoutOf (cx : Ctx) (m : Memo) (t : Lean.Expr) : Except Err Entry × Memo :=
  let (r, s) := (Of.query t).runIn cx { toMemo := m }
  (r, s.toMemo)

def tupleOf (cx : Ctx) (m : Memo) (t : Lean.Expr) : Except Err (Option Ty) × Memo :=
  let (r, s) := (Of.tuple t).runIn cx { toMemo := m }
  (r, s.toMemo)

end Hpl.Layout
