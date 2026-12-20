module

public import Hpl.Base.Options
public import Hpl.Base.Target
import Hpl.Base.Fail
import Hpl.Front.LeanWf
import Hpl.Front.Fresh
import Hpl.Front.FloatLiteral
import Hpl.Front.Boundary
public import Hpl.Front.Import.Ty
public import Hpl.Front.IRUtil
public import Lean.Compiler.LCNF.Basic
import Leaner.Annot.Ext
public import Hpl.Front.Import.Lty
public import Hpl.Front.Import.Layout
public import Hpl.Front.Import.Ask
import Lean.Compiler.ExportAttr
import Hpl.Front.IR.ClosureAbi

open Leaner
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Import

structure Static where
  name : Name
  key : Ty.Lean
  elem : Ty
  vals : Array Nat
  ret : Ty
  e : Hpl.Expr

structure Jump where
  args : Array (Option (Nat ⊕ Bool))
  known : PersistentHashMap FVarId Bool

structure Locals where
  statics : Std.HashMap FVarId Static := {}
  vars : Std.HashMap FVarId (Var × Ty) := {}
  jps : Std.HashMap FVarId (JoinId × List (Option Ty)) := {}
  incoming : Std.HashMap FVarId (List Jump) := {}
  natLits : Std.HashMap FVarId Nat := {}
  monoTys : Std.HashMap FVarId Lean.Expr := {}

structure St extends Locals where
  next : Nat := 0
  names : Array (Var × Name) := #[]
  callees : Array Name := #[]
  exts : Std.HashMap Name ExtFn := {}
  pre : Array (Var × Place.TL × Hpl.Expr) := #[]
  wants : Array (Var × Ty) := #[]
  ltys : Std.HashMap Var Place.LTy := {}
  keys : Std.HashMap Var Ty.Lean := {}
  receivers : Std.HashMap Var Ty.Lean := {}
  keyMemo : Std.HashMap Lean.Expr Ty.Lean := {}
  thints : Array (Var × Ty) := #[]
  objects : Std.HashMap Var Place.TL := {}
  shapes : Array (Var × ShapeFact) := #[]
  origins : Std.HashMap Var Boundary.Site := {}

structure ImportCx where
  cfg : Hpl.Options.FrontCfg
  layout : Layout.Inputs

def ImportCx.ofEnv (cfg : Hpl.Options.FrontCfg) (env : Environment) : ImportCx :=
  { cfg, layout := { pol := cfg.toLayoutPolicy, tgt := cfg.target.layout, unboxed := unboxedAttr.hasTag env, cAbi := cLayoutAttr.hasTag env } }

def ImportCx.withCfg (cx : ImportCx) (f : Hpl.Options.FrontCfg → Hpl.Options.FrontCfg) : ImportCx :=
  let cfg := f cx.cfg
  { cfg, layout := { cx.layout with pol := cfg.toLayoutPolicy, tgt := cfg.target.layout } }

abbrev DropTable := Std.HashMap Ty.Lean DropTy

structure Subst where
  csimpCopies : Std.HashMap Name Name := {}
  csimpMade : Std.HashMap Name Name := {}
  csimpLoops : Array Name := #[]
  csimpSkip : Array (Name × String) := #[]
  cloneSkip : Array (Name × String) := #[]

structure ImportIn where
  cx : ImportCx
  hpl : Std.HashSet Name := {}
  exports : Std.HashMap String Name := {}
  outs : Std.HashMap Name Name := {}
  subst : Subst := {}

structure ImportTables where
  layout : Layout.State := {}
  facts : Layout.Facts := {}
  drops : DropTable := {}
  lty : LtyTables := {}
  deriving Inhabited

structure Ctx where
  decl : Name
  cx : ImportCx
  keyTypes : Std.HashMap FVarId Lean.Expr := {}
  refine : Std.HashMap FVarId Lean.Expr := {}
  rename : Name → Name := id
  papRename : Name → Name := id
  ret : Ty := .obj
  retKey : Option Ty.Lean := none
  known : PersistentHashMap FVarId Bool := {}

structure Batch where
  places : Lty.State := {}
  tables : ImportTables := {}

structure Run extends Batch where
  st : St := {}

abbrev M := ReaderT Ctx (ExceptT Err (StateT Run Ask))

instance : MonadStateOf St M where
  get := return (← getThe Run).st
  set s := modifyThe Run fun r => { r with st := s }
  modifyGet f := modifyGetThe Run fun r => let (a, s) := f r.st; (a, { r with st := s })

def tables : M ImportTables := return (← getThe Run).tables

def zoom {τ α : Type} [Inhabited τ] (get : Run → τ) (put : τ → Run → Run) (x : ExceptT Err (StateT τ Ask) α) : M α := fun _ => ExceptT.mk do
  let sub ← modifyGetThe Run fun r => (get r, put default r)
  let (a, t) ← StateT.lift ((ExceptT.run x).run sub)
  modifyThe Run (put t)
  pure a

def lty {α : Type} (x : LtyM α) : M α := zoom (·.places) (fun p r => { r with places := p }) x

abbrev TablesM := StateT Batch LeanM

def M.build {α : Type} (x : M α) (c : Ctx) (s : St := {}) : TablesM (α × St) := fun batch => ExceptT.mk do
  let (r, run) ← ((x c).run).run { toBatch := batch, st := s }
  return r.map fun a => ((a, run.st), run.toBatch)

def buildTables {α : Type} (x : TablesM α) (t : ImportTables) : LeanM (α × ImportTables) := do
  let (a, batch) ← x.run { tables := t }
  match batch.tables.lty.merge batch.places with
  | .error e => throw e
  | .ok lty => return (a, { batch.tables with lty })

def withDecl (name : Name) (body : M α) : M α := do
  let saved ← modifyGet fun s => (s.toLocals, { s with toLocals := {} })
  try
    withReader (fun c => { decl := name, cx := c.cx, rename := c.rename, papRename := c.papRename }) body
  finally
    modify fun s => { s with toLocals := saved }

def hplNames (env : Environment) : Std.HashSet Name :=
  env.constants.fold (init := {}) fun s n _ => if Fresh.hplLike n then s.insert n else s

def exportImpls (env : Environment) : Std.HashMap String Name :=
  (List.range env.header.moduleNames.size).foldl (init := {}) fun m i =>
    (exportAttr.ext.getModuleEntries env i).foldl (fun m (n, s) => m.insert s.toString n) m

def ImportIn.ofEnv (cfg : Hpl.Options.FrontCfg) (env : Environment) (subst : Subst) : ImportIn :=
  { cx := ImportCx.ofEnv cfg env, hpl := hplNames env, exports := exportImpls env, subst }

def unrefined (rb : Std.HashMap Name Name) (g : Name) : Name := rb.getD g g

def fail (msg : MessageData) : M α := do
  throw (.cannot (toString (← read).decl) msg)

instance : Supply k St := { get := St.next, set := fun s n => { s with next := n } }

def bindVar (fv : FVarId) (ty : Ty) (n : Name := .anonymous) : M Var := do
  let x ← fresh
  unless n.isAnonymous do modify fun s => { s with names := s.names.push (x, n) }
  modify fun s => { s with vars := s.vars.insert fv (x, ty) }
  return x

def knownObjs? (t : Lean.Expr) : LeanM (Option Nat) := do
  let .const c _ := t.getAppFn | return none
  unless (← tyOf? t) == some .obj do return none
  if c == ``String then return some 0
  if opaqueTypes.contains c || (← trivialImpure? c).isSome then return none
  let some (.inductInfo { ctors := [ctor], numIndices := 0, .. }) ← constOf? c | return none
  let ⟨info, _⟩ ← ctorLayout ctor
  return if info.size + info.usize + info.ssize == 0 then none else some info.size

def dropCells? (bits : Nat) (t : Lean.Expr) : LeanM (Option (List (Nat × Nat × List (Option Lean.Expr)))) := do
  let .const n us := t.getAppFn | return none
  if opaqueTypes.contains n || t.hasLooseBVars then return none
  unless (← tyOf? t) == some .obj do return none
  if (← trivialImpure? n).isSome then return none
  let some (.inductInfo ii) ← constOf? n | return none
  if ii.numIndices != 0 || t.getAppNumArgs != ii.numParams || (← implCellsF ii) then return none
  let mut out := []
  for (c, cidx) in ii.ctors.zipIdx do
    let some (.ctorInfo ci) ← constOf? c | return none
    let ⟨info, layout⟩ ← ctorLayout c
    if info.size + info.usize + info.ssize == 0 then continue
    let mut ty := ci.type.instantiateLevelParams ci.levelParams us
    for a in t.getAppArgs do
      let .forallE _ _ b _ := ty | return none
      ty := b.instantiate1 a
    let mut objs := []
    for (fi, j) in layout.toList.zipIdx do
      let .forallE _ dom b _ := ty | return none
      if let .object _ _ := fi then
        let dom := dom.consumeMData
        objs := objs ++ [if dom.hasLooseBVars || dom.hasFVar then none else some dom]
      ty := b.instantiate1 (mkConst (.num `_hpl_field j))
    out := out ++ [(cidx, 8 + bits / 8 * (info.size + info.usize) + info.ssize, objs)]
  return some out

def sameType (t d : Lean.Expr) : Bool := d.getAppFn == t.getAppFn && d.getAppArgs == t.getAppArgs

def recCells? (bits : Nat) (t : Lean.Expr) : LeanM (Option (List (Nat × Nat × List (Option Lean.Expr)))) := do
  let some cells ← dropCells? bits t | return none
  return if cells.any (·.2.2.any fun d => d.any (sameType t)) then some cells else none

def dropBound : Nat := 4096

def dropClose (bits : Nat) (base : DropTable) : List Lean.Expr → Nat → DropTable → LeanM DropTable
  | [], _, new => pure new
  | t :: _, 0, _ => throwMsg m!"leaner: internal: the drop types reachable from `{t}` exceed {dropBound}"
  | t :: rest, fuel + 1, new => do
    let key ← runtimeKey t
    if base.contains key || new.contains key then return ← dropClose bits base rest fuel new
    let some cells ← recCells? bits t | dropClose bits base rest fuel new
    let mut more := rest
    let mut ctors : Array DropCtor := #[]
    for (cidx, bytes, objs) in cells do
      let mut fs : Array DropField := #[]
      for d in objs do
        match d with
        | some d =>
          if sameType t d then fs := fs.push (.ty key)
          else if (← recCells? bits d).isSome then
            more := d :: more
            fs := fs.push (.ty (← runtimeKey d))
          else fs := fs.push .any
        | none => fs := fs.push .any
      ctors := ctors.push { cidx, objs := fs.toList, bytes }
    dropClose bits base more fuel (new.insert key { key, ctors := ctors.toList })

abbrev DropM := ExceptT Err (StateT DropTable Ask)

def dropTyOf? (bits : Nat) (t : Lean.Expr) : DropM (Option Ty.Lean) := do
  unless (← recCells? bits t).isSome do return none
  let new ← dropClose bits (← get) [t] dropBound {}
  modify fun tbl => new.fold (fun m k v => m.insert k v) tbl
  return some (← runtimeKey t)

def dropTy? (t : Lean.Expr) : M (Option Ty.Lean) := do
  zoom (·.tables.drops) (fun d s => { s with tables := { s.tables with drops := d } })
    (dropTyOf? (← read).cx.cfg.target.bits t)

def takeLayout : M (Layout.State × Layout.Facts) :=
  modifyGetThe Run fun r => ((r.tables.layout, r.tables.facts), { r with tables := { r.tables with layout := {}, facts := {} } })

def putLayout (l : Layout.State) (f : Layout.Facts) : M Unit :=
  modifyThe Run fun r => { r with tables := { r.tables with layout := l, facts := f } }

partial def layoutAsk (a : Layout.Ask) : M (Option Ty) := do
  let (l, f) ← takeLayout
  match Layout.decide (← read).cx.layout f l a with
  | (.ok r, l') => putLayout l' f; return r
  | (.error (.fail e), l') => putLayout l' f; throw (.ex e)
  | (.error (.need q), _) =>
    let f' ← try gatherLayout f q catch e => do putLayout l {}; throw e
    putLayout l f'
    layoutAsk a

def layoutOf (t : Lean.Expr) (depth : Nat := 0) (tuple : Bool := false) : M (Option Ty) :=
  layoutAsk (if tuple then .tuple t else .ty t depth)

def modifyLayout (f : Layout.State → Layout.State) : M Unit := do
  let (l, fs) ← takeLayout
  putLayout (f l) fs

private def memoKey (refined : Lean.Expr) : M Ty.Lean := do
  match (← get).keyMemo[refined]? with
  | some k => pure k
  | none => do
    let k ← runtimeKey refined
    modify fun s => { s with keyMemo := s.keyMemo.insert refined k }
    pure k

def keyFor (fv : FVarId) (mono : Lean.Expr) : M Ty.Lean := do
  let ctx ← read
  memoKey (ctx.keyTypes.getD fv (ctx.refine.getD fv mono))

def hint (x : Var) (ty : Ty) (fv : FVarId) (mono : Lean.Expr) : M Unit := do
  modify fun s => { s with monoTys := s.monoTys.insert fv mono }
  let k ← keyFor fv mono
  modify fun s => { s with keys := s.keys.insert x k }
  if ty != .obj then return
  let mono := if k == .anyTy then anyExpr else mono
  let lt ← lty (ltyOf mono)
  modify fun s => { s with ltys := s.ltys.insert x lt }
  let count ← try liftM (knownObjs? mono) catch _ => pure none
  let drop ← try dropTy? mono catch _ => pure none
  if let some o := Place.ObjectFacts.of count drop then
    let key ← match drop with | some i => pure i | none => memoKey mono
    let src : Place.TL := { ty := lt, lay := .obj, key, facts := { object := some o } }
    modify fun s => { s with objects := s.objects.insert x src }
  let mono' := (← read).refine.getD fv mono
  let u? ← layoutOf mono'
  if let .const c [] := mono' then
    let ats ← attrsOf c
    if (ats.unboxed || ats.cLayout) && !(u? matches some (.struct ..)) then
      unless (← trivialImpure? c).isSome do
        let e := ((← read).decl, x, toString mono')
        modifyLayout fun s => { s with unboxedMiss := s.unboxedMiss.push e }
  match u? with
  | some u@(.sum _) | some u@(.struct ..) | some u@(.arr _) | some u@(.adt _) | some u@(.int) => modify fun s => { s with wants := s.wants.push (x, u) }
  | some u => if u != .obj && (← read).refine.contains fv then modify fun s => { s with wants := s.wants.push (x, u) }
  | none =>
    let t := (← read).refine.getD fv mono
    let .const c _ := t.getAppFn | return
    if !Ty.isProduct c then return
    let some (.inductInfo { ctors := [_], .. }) ← constOf? c | return
    if let some (.struct n r) ← (try layoutOf t (tuple := true) catch _ => pure none) then
      if r.fields.length ≥ 2 then modify fun s => { s with thints := s.thints.push (x, .struct (.tuple n) r) }

def alias (fv : FVarId) (v : Var × Ty) : M Unit :=
  modify fun s => { s with vars := s.vars.insert fv v }

def Locals.erasedValue (l : Locals) (fv : FVarId) : Bool :=
  l.monoTys[fv]?.any Shape.erasedValue

def useVar (fv : FVarId) : M (Var × Ty) := do
  if (← get).erasedValue fv then
    let y ← fresh
    modify fun s => { s with pre := s.pre.push (y, .erased, .lit .erased), keys := s.keys.insert y .erasedTy }
    return (y, .obj)
  if let some v := (← get).vars[fv]? then return v
  if let some st := (← get).statics[fv]? then
    let y ← fresh
    modify fun s => { s with pre := s.pre.push (y, .stated st.key st.ret, st.e), keys := s.keys.insert y st.key }
    return (y, st.ret)
  fail m!"variable {fv.name} has a type outside the subset ({subsetNote})"

def originOf (s : St) : Hpl.Expr → Option Boundary.Site
  | .prim f _ => (s.exts[f]?).bind Boundary.extResultSite
  | .op (.clo o) _ => Boundary.cloResultSite o
  | .ap .. => some .apArg
  | .proj _ z | .field _ z | .vfield _ _ z => if (s.keys[z.var]?).any (·.leanOnly) then some .taskPayload else none
  | _ => catchall% none

def preLet (key : Ty.Lean) (ty : Ty) (e : Hpl.Expr) (conv : Option Conversion := none) : M Var := do
  let e := e.withPlan conv
  let y ← fresh
  modify fun s =>
    let origins := match originOf s e with
      | some o => s.origins.insert y o
      | none => s.origins
    { s with pre := s.pre.push (y, Place.TL.stated key ty, e), keys := s.keys.insert y key, origins }
  return y

def keyOfVar (x : Var) : M Ty.Lean := do
  let some k := (← get).keys[x]? | fail m!"missing type key for x_{x}"
  return k

def takePre : M (Array (Var × Place.TL × Hpl.Expr)) :=
  modifyGet fun s => (s.pre, { s with pre := #[] })

def coerce (x : Var) (hv want : Ty) (edge : Conversion.Edge) (explicit : Option (Ty.Lean → Option Boundary.Site) := none) (use : Option Ty.Lean := none) : M Var := do
  if Ty.sameRep hv want then return x
  let k ← keyOfVar x
  let r := Ty.Lean.converted { src := hv, dst := want } k k use
  let s ← get
  let site := if hv == .obj then s.origins[x]? else if let some e := explicit then e k else match edge with
    | .arg f i => (s.exts[f]?).bind (Boundary.extArgSite · i)
    | .capture f _ => some (.papArg (!s.exts.contains f))
    | .applyFn | .applyArg _ => some .apArg
    | .param _ | .result _ | .field .. | .component _ | .element _ | .operation .. | .applyResult | .join .. | .ret | .scrut | .localValue => none
  let conv := some { Conversion.coerce k hv want edge site with dst := ⟨r, want⟩ }
  match hv, want with
  | .obj, s => preLet r s (.unbox s (.of x)) conv
  | s, .obj => preLet r .obj (.box s (.of x)) conv
  | _, _ => fail m!"a value of type {repr hv} is used where {repr want} is expected"

def useArg (a : Arg .pure) (want : Ty) (edge : Conversion.Edge) (explicit : Option (Ty.Lean → Option Boundary.Site) := none) (use : Option Ty.Lean := none) : M Operand := Operand.of <$> do
  match a with
  | .fvar fv =>
    if want == .obj && !(← get).vars.contains fv && (← get).monoTys[fv]? == some (.const ``lcVoid []) then
      return ← preLet .erasedTy .obj (.lit .erased)
    let (x, t) ← useVar fv; coerce x t want edge explicit use
  | .erased | .type .. =>
    unless want == .obj do fail m!"erased argument where a {repr want} is expected"
    preLet .erasedTy .obj (.lit .erased)

def tyOrFail (t : Lean.Expr) (what : MessageData) : M Ty := do
  let some ty ← tyOf? t | fail m!"{what} has type `{t}`, whose representation hpl does not support ({subsetNote})"
  return ty

def foldFloat? (f : Name) (args : Array (Arg .pure)) : M (Option (Ty × Lit)) := do
  let nats := (← get).natLits
  let bools := (← read).known
  return foldFloatLiteral? f args fun a => do
    let .fvar x := a | none
    nats[x]?.map Lit.nat <|> (bools.find? x).map Lit.bool

end Hpl.Import
