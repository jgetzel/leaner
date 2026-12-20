module

public import Hpl.Base.Fail
public import Hpl.Front.Typed.Sites
import Hpl.Front.Typed.Static
public import Hpl.Front.Typed.Witness
public import Hpl.Front.CodeKit
import Hpl.Front.Boundary
import Hpl.Front.FloatLiteral
import Hpl.Front.IR.Names
import Hpl.Front.Import.Abi
import Hpl.Front.Import.Ty
import Hpl.Front.PrimSym
import Hpl.Front.TargetIR

public section

namespace Hpl.Typed

open Lean Compiler.LCNF Transport

namespace Emit

structure Param where
  mode : Mode := {}
  borrow : Bool
  copyable : Bool
  refusal? : Option Fail := none

structure Contract where
  params : Array Param
  result : Mode := {}

structure Config where
  target : Target.Target
  facts : Transport.Facts
  contracts : Std.HashMap Name Contract := {}
  copySpines : Std.HashMap Lean.Expr (List (Nat × List Nat)) := {}
  imports : Std.HashMap Name ExtFn := {}
  boxed : ClosureKey → Except String String := fun k => .error s!"missing closure entry for `{k.name}`"

structure Transfer where
  site : Site
  plan? : Option Plan

structure Emitted where
  decl : Hpl.Decl
  externs : Array ExtFn
  witnesses : Witnesses
  vars : Std.HashMap FVarId Var
  joins : Std.HashMap FVarId JoinId
  transfers : Array Transfer

private structure Context extends Config where
  bodies : Std.HashMap Name Body
  cold : Bool
  hints : Std.HashMap Name ExtFn
  internalConstants : NameSet
  tables : Std.HashMap Name StaticArray
  signatures : Std.HashMap Name Signature
  transfers : Array Transfer

private structure Ref where
  x : Var
  type : Place.TL
  literal? : Option Lit := none

private structure Join where
  id : JoinId
  params : Array Place.TL

private abbrev FieldOwner := Var × Name

private structure Fields where
  refs : Std.HashMap Nat Ref := {}
  reads : Array (Var × Place.TL × Hpl.Expr) := #[]

private structure State where
  pos : Nat := 0
  fields : Std.HashMap FieldOwner Fields := {}
  next : Nat := 0
  vars : Std.HashMap FVarId Ref := {}
  arrays : Std.HashMap FVarId StaticArray := {}
  joins : Std.HashMap FVarId Join := {}
  pre : Array (Var × Place.TL × Hpl.Expr) := #[]
  shapes : Array (Var × ShapeFact) := #[]
  externs : Std.HashMap Name ExtFn := {}

private abbrev M := ReaderT Context (StateT State (Except String))

private def takeSite (expected : SiteKind → Bool) : M Transfer := do
  let pos := (← get).pos
  let some t := (← read).transfers[pos]? | throw s!"missing transport at position {pos}"
  unless expected t.site.kind do throw s!"unexpected {t.site.kind.describe} at position {pos}"
  modify fun s => { s with pos := pos + 1 }
  return t

private def fresh : M Nat :=
  modifyGet fun s => (s.next, { s with next := s.next + 1 })

private def bind (id : FVarId) (r : Ref) : M Unit := do
  if (← get).vars.contains id then throw s!"duplicate binding for {id.name}"
  modify fun s => { s with vars := s.vars.insert id r }

private def lookup (id : FVarId) : M Ref := do
  let some r := (← get).vars[id]? | throw s!"missing value for {id.name}"
  return r

private def emit (t : Place.TL) (e : Hpl.Expr) : M Ref := do
  let x ← fresh
  modify fun s => { s with pre := s.pre.push (x, t, e) }
  return ⟨x, t, if let .lit l := e then some l else none⟩

private def takePre : M (Array (Var × Place.TL × Hpl.Expr)) :=
  modifyGet fun s => (s.pre, { s with pre := #[] })

private def physical (storage : Lean.Expr) : M Ty := do
  (← read).facts.physical storage

private def statedWith (facts : Transport.Facts) (v : View) (lay : Ty) (name : Name := .anonymous) : Except String Place.TL := do
  if v.role != .value then
    unless lay == .obj do throw s!"non-value with layout {lay.show}"
    return .erased
  let t := v.storage.consumeMData
  let key ← facts.runtimeKey t
  let mut tl := Place.TL.stated key lay
  if lay == .obj then
    if let some ty := facts.layouts[v.storage]? then
      if !ty.isScalar && ty != .obj then tl := tl.setHint (some ty)
  return { tl with facts := { nat := t.isConstOf ``Nat, range := t.isConstOf ``Std.Legacy.Range,
                               name := if name.isAnonymous then none else some name } }

private def stated (v : View) (lay : Ty) (name : Name := .anonymous) : M Place.TL := do
  statedWith (← read).facts v lay name

private def native (v : View) (name : Name := .anonymous) : M Place.TL := do
  stated v (← physical v.storage) name

private def checkSame (t : Transfer) : M Unit := do
  if let some p := t.plan? then
    unless p.source.physical.sameRep p.target.physical && (p.operation matches .identity | .retag) do
      throw s!"{t.site.kind.describe} needs an explicit result adapter"

private def adapt (t : Transfer) (r : Ref) (dst : Place.TL) (edge : Conversion.Edge)
    (site : Option Boundary.Site := none) : M Ref := do
  let src := r.type.lay
  let want := dst.lay
  let same := src.sameRep want
  let fail := fun why => s!"{t.site.kind.describe} ({src.show} to {want.show}): {why}"
  if let some p := t.plan? then
    unless src.sameRep p.source.physical && want.sameRep p.target.physical do
      throw (fail s!"planned {p.source.physical.show} to {p.target.physical.show}")
    if let .outer direction := p.operation then
      if p.layout matches .arr _ then
        let actual := if direction == .pack then r.type else dst
        let field := if direction == .pack then p.target else p.source
        let placed := field.arrayImage && t.site.fieldOwner?.isSome && site.isNone
        unless (placed || (site.bind Boundary.requires matches some .lean)) && src == .obj && want == .obj &&
            actual.key.explicit && actual.hint.any (p.layout.sameStorage) do
          throw (fail "missing array image conversion")
    if let .image direction := p.operation then
      let some b := p.boundary? | throw (fail "missing image boundary")
      let expected : Boundary.Site ← match direction, b.access with
        | .pack, .value => pure (Boundary.Site.externParam .obj false false)
        | .unpack, .value => pure (.externResult false)
        | .unpack, .constRead => pure .constRead
        | _, _ => throw (fail "invalid image direction")
      let actual := if direction == .pack then r.type else dst
      let key ← (← read).facts.runtimeKey b.formal
      unless site == some expected && src == .obj && want == .obj && r.type.key == dst.key &&
          actual.key.explicit && (actual.hint.getD actual.lay).sameStorage p.layout && key == actual.key do
        throw (fail "missing recursive image conversion")
    if p.operation == .cffi then
      let actual ← match site with
        | some (.cffiArg (some arg)) => do
          unless (CArg.want .obj (some arg)).sameRep p.layout do throw (fail "inconsistent C FFI argument")
          pure r.type
        | some (.externResult false) => pure dst
        | _ => throw (fail "missing C FFI call position")
      unless actual.lay.sameRep p.layout || (actual.key.explicit && actual.hint == some p.layout) do
        throw (fail "missing C FFI layout evidence")
  else if !same || want != .obj then throw (fail "invalid erased transport")
  if same then return r
  let c := { Conversion.coerce dst.key src want edge site with src := ⟨r.type.key, src⟩ }
  emit dst (.conv { Conv.ofPlan c with slot := site.any Boundary.Site.slot } (.of r.x))

private def operand (t : Transfer) (pos : Position) (lay : Ty) (edge : Conversion.Edge)
    (site : Option Boundary.Site := none) : M Hpl.Operand := do
  if t.site.role != .value || t.site.cleared?.isSome then
    unless lay == .obj do throw s!"{t.site.kind.describe}: erased value at {lay.show}"
    return .of (← emit .erased (.lit .erased)).x
  let .fvar x := pos.operand.arg | throw s!"missing operand of {t.site.kind.describe}"
  let dst ← stated t.site.target.view lay
  return .of (← adapt t (← lookup x) dst edge site).x

private def finishWith (t : Transfer) (b : Binder) (lay : Ty) (edge : Conversion.Edge)
    (site : Option Boundary.Site) (make : Place.TL → M Ref) : M Unit := do
  let dst ← native b.view b.binderName
  let src ← if lay.sameRep dst.lay then pure dst else stated t.site.source.view lay
  bind b.fvarId (← adapt t (← make src) dst edge site)

private def finish (t : Transfer) (b : Binder) (lay : Ty) (e : Hpl.Expr) (edge : Conversion.Edge)
    (site : Option Boundary.Site := none) : M Unit :=
  finishWith t b lay edge site (emit · e)

private def argument (id : FVarId) (i : Nat) : M (Transfer × Position) := do
  let t ← takeSite fun
    | .argument x _ p _ => x == id && p.index == i
    | _ => false
  let .argument _ _ p _ := t.site.kind | throw "missing argument position"
  return (t, p)

private def rhs (id : FVarId) : M Transfer :=
  takeSite fun
    | .rhs x _ _ => x == id
    | _ => false

private def fieldSite (port : Option Port) : Option Boundary.Site :=
  if port.any (·.rawSlot) then some .erased else none

private def openFields (owner : FieldOwner) : M (Option FieldOwner) := do
  if (← get).fields.contains owner then return none
  modify fun s => { s with fields := s.fields.insert owner {} }
  return some owner

private def closeFields (owner? : Option FieldOwner) (k : Hpl.Code) : M Hpl.Code := do
  let some owner := owner? | return k
  let some fs := (← get).fields[owner]? | throw s!"missing projections of `{owner.2}`"
  modify fun s => { s with fields := s.fields.erase owner }
  return Hpl.Code.wrapPlainArr fs.reads k

private def readField (owner : FieldOwner) (i : Nat) (slot : Slot) (t : Place.TL) : M Ref := do
  if let some r := (← get).fields[owner]?.bind (·.refs[i]?) then
    if r.type.semantic.beq t.semantic then return r
  let x ← fresh
  let r := { x, type := t : Ref }
  modify fun s => { s with fields := s.fields.modify owner fun fs =>
    { refs := fs.refs.insert i r, reads := fs.reads.push (x, t, .proj slot (.of owner.1)) } }
  return r

private def project (t : Transfer) (b : Binder) (base : Ref) (f : Field) (grouped : Bool) :
    M (Option FieldOwner) := do
  let site := fieldSite (t.plan?.map (·.source))
  match ← (← read).facts.fieldAccess f with
  | .alias =>
    finish t b base.type.lay (.var (.of base.x)) .localValue site
  | .slot s =>
    unless base.type.lay == .obj do throw s!"projection `{f.ctor}` on {base.type.lay.show}"
    if grouped then
      let owner := (base.x, f.ctor)
      let opened ← openFields owner
      finishWith t b s.ty .localValue site (readField owner f.index s)
      return opened
    finish t b s.ty (.proj s (.of base.x)) .localValue site
  | .erased =>
    if b.role == .value then throw s!"missing runtime field {f.index} for `{f.ctor}`"
    finish t b .obj (.lit .erased) .localValue
  return none

private def construct (b : Binder) (app : Application) (c : Cell) : M Unit := do
  let info := c.runtime.ctorInfo
  unless c.runtime.fieldInfo.size == c.fields.size do
    throw s!"construction of `{c.ctor}` requires computed fields"
  let mut fields := #[]
  let mut alias? := none
  for i in [:app.args.size] do
    let (t, pos) ← argument b.fvarId i
    let .argument _ _ _ field? := t.site.kind | throw "missing constructor argument"
    let some f := field? | continue
    let site := fieldSite (t.plan?.map (·.target))
    match ← (← read).facts.fieldAccess f with
    | .alias =>
      let lay ← physical app.result.storage
      alias? := some (← operand t pos lay .localValue site)
    | .erased =>
      if pos.operand.role == .value then throw s!"erased field {f.index} of `{c.ctor}`"
    | .slot s =>
      let a ← operand t pos s.ty (.field info.cidx s) site
      fields := fields.push (s, a)
  let t ← rhs b.fvarId
  let lay ← physical t.site.source.view.storage
  if c.impureTrivial.isSome then
    let some a := alias? | throw s!"missing live field for `{c.ctor}`"
    return ← finish t b lay (.var a) .localValue
  if lay.isScalar then
    unless fields.isEmpty do throw s!"enumeration `{c.ctor}` has runtime fields"
    let lit := if lay == .bool then Lit.bool (info.cidx != 0) else .int lay info.cidx
    return ← finish t b lay (.lit lit) .localValue
  finish t b .obj (.ctor info.cidx info.size info.usize info.ssize fields.toList) .localValue

private def boxedArgs (id : FVarId) (start stop : Nat) (capture? : Option Name := none) :
    M (List Hpl.Operand) := do
  let mut args := #[]
  for i in [start:stop] do
    let (t, pos) ← argument id i
    unless pos.convention == .boxed do throw s!"expected boxed operand at position {i}"
    let (edge, site) := match capture? with
      | some f => (Conversion.Edge.capture f i, Boundary.Site.papArg true)
      | none => (.applyArg (i - start), .apArg)
    args := args.push (← operand t pos .obj edge (some site))
  return args.toList

private def applyResult (b : Binder) (lay : Ty) (e : Hpl.Expr) (edge : Conversion.Edge)
    (site : Option Boundary.Site) (tail? : Option (List Hpl.Operand)) : M Unit := do
  let some args := tail? | return ← finish (← rhs b.fvarId) b lay e edge site
  let t ← takeSite fun
    | .tail x _ => x == b.fvarId
    | _ => false
  let r ← emit (← stated t.site.source.view lay) e
  let f ← adapt t r (← stated t.site.target.view .obj) edge site
  finish (← rhs b.fvarId) b .obj (.ap (.of f.x) args) .applyResult (some .apArg)

private def indirect (b : Binder) (x : FVarId) (app : Application) : M Unit := do
  let t ← takeSite fun
    | .callee y f _ => y == b.fvarId && f == x
    | _ => false
  let .callee _ _ call := t.site.kind | throw "missing boxed call"
  let f ← adapt t (← lookup x) (← stated t.site.target.view .obj) .applyFn (some .apArg)
  let split := match call.target with
    | .known _ => app.args.size - app.extra
    | _ => app.args.size
  let args ← boxedArgs b.fvarId 0 split
  let tail? ← if split < app.args.size then some <$> boxedArgs b.fvarId split app.args.size else pure none
  applyResult b .obj (.ap (.of f.x) args) .applyResult (some .apArg) tail?

private def externalKind (facts : Transport.Facts) (sig : Signature) (entry : AbiEntry) : Except String ExtKind := do
  let n := sig.name
  let attrs := entry.attrs
  if let some sym := attrs.cffi then return ← facts.cffiKind n sym
  match attrs.extern.bind (getExternEntryFor · `c) with
  | some (.standard _ symbol) => return .standard symbol
  | some (.inline _ pattern) => return .inline pattern
  | some .opaque | none =>
    unless attrs.isLocal || entry.publicSig?.isSome do throw s!"no public symbol for `{n}`"
    if entry.symbol.isEmpty || attrs.closedTerm then throw s!"invalid external reference to `{n}`"
    return if sig.params.isEmpty then .const entry.symbol attrs.simpleGround else .lean entry.symbol
  | _ => throw s!"unsupported external implementation of `{n}`"

def resultLayout? (v : View) (impure : Lean.Expr) : Option Ty := do
  guard ((v.role == .void) == (impure == ImpureType.void))
  Import.ofImpureResult? impure

def external (facts : Transport.Facts) (sig : Signature) : Except String ExtFn := do
  let n := sig.name
  let some entry := facts.abi[n]? | throw s!"missing ABI metadata for `{n}`"
  let kind ← externalKind facts sig entry
  let some abi := entry.impureSig? <|> entry.publicSig? | throw s!"missing impure signature of `{n}`"
  let (ps, ret) ← Import.abiSignature n abi
  unless abi.params.size == sig.params.size do throw s!"inconsistent ABI for `{n}`"
  let poly (v : View) (index : Option Nat) :=
    v.logical.consumeMData.isFVar || (Extern.runtimeParameter? facts n sig.scheme index).isSome
  let mut params := #[]
  let mut paramKeys := #[]
  let mut voids := #[]
  for b in sig.params, p in ps, i in [:sig.params.size] do
    unless (b.role == .void) == p.isNone do throw s!"inconsistent void argument {i} of `{n}`"
    let some p := p |
      voids := voids.push i
      continue
    unless p.ty.sameRep (← facts.physical b.view.storage) && (!p.erased || b.role != .value) do
      throw s!"inconsistent ABI argument {i} of `{n}`"
    params := params.push { p with poly := poly b.view (some i) }
    paramKeys := paramKeys.push (← statedWith facts b.view p.ty).key
  if let .cffi _ _ args _ _ := kind then
    unless args.length == params.countP (!·.erased) && args.length == sig.params.countP (·.role == .value) &&
        sig.result.role == .value do
      throw s!"inconsistent C FFI signature of `{n}`"
  unless resultLayout? sig.result abi.type == some ret && ret.sameRep (← facts.physical sig.result.storage) do
    throw s!"inconsistent ABI result of `{n}`"
  let keys := some (paramKeys.toList, (← statedWith facts sig.result ret).key)
  let int := facts.nested?.any (·.cx.pol.flags.int) && (kind matches .standard _) && (Prim.op? n matches some (.int _))
  let foreign := (kind matches .standard _ | .inline _) && !entry.attrs.runtime
  return { name := n, kind, params := params.toList, ret, voids := voids.toList
           rpoly := poly sig.result none, int, foreign, keys }

private def externalFn (sig : Signature) (app : Application) : M ExtFn := do
  let cfg ← read
  let n ← if copyPrim sig.name then do
    let some x := app.args[1]? | throw "missing copy argument"
    let some sp := cfg.copySpines[x.expected.storage]? | throw s!"missing copy contract for {x.expected.logical}"
    if sp.isEmpty then pure sig.name else do
      let name := spineCopyName false sp
      if cfg.signatures.contains name then throw s!"copy primitive `{name}` conflicts with a declaration"
      pure name
  else pure sig.name
  if let some e := (← get).externs[n]? then return e
  let e ← match cfg.imports[n]? with
    | some e => pure e
    | none => external cfg.facts sig
  let e := if copyPrim sig.name then
    { e with name := n, params := e.params.map fun p => { p with borrow := !p.erased } }
    else e
  modify fun s => { s with externs := s.externs.insert n e }
  return e

private def imagePort (facts : Transport.Facts) (e : ExtFn) (b : Boundary) (direction : Direction) : Bool := Id.run do
  let some (params, result) := e.keys | return false
  let .ok key := facts.runtimeKey b.formal | return false
  match b.index with
  | none => return direction == .unpack && !b.borrow && e.ret == .obj && !e.rpoly && key == result
  | some i =>
    let j := i - (e.voids.filter (· < i)).length
    let some p := e.params[j]? | return false
    return direction == .pack && !e.voids.contains i && p.ty == .obj && !p.erased && !p.poly &&
      b.borrow == p.borrow && params[j]? == some key

private def checkExternal (e : ExtFn) (start : Nat) : M Unit := do
  let transfers := (← read).transfers
  let mut choice : Option (Option Native) := none
  for i in [start:(← get).pos] do
    let some t := transfers[i]? | throw s!"missing external transfer {i} of `{e.name}`"
    let some p := t.plan? | continue
    let port := match t.site.source.convention with
      | .boundary n k => Convention.boundary n k
      | _ => t.site.target.convention
    let .boundary n index := port | continue
    unless e.name == n do throw s!"invalid external call at {t.site.kind.describe}"
    if choice.any (· != p.native?) then throw s!"mixed call conventions for `{n}`"
    choice := some p.native?
    if let some b := p.boundary? then
      unless p.native?.isNone && b.decl == n && b.index == index do throw s!"invalid ABI position at {t.site.kind.describe}"
      if let .image direction := p.operation then
        unless imagePort (← read).facts e b direction do throw s!"invalid image port at {t.site.kind.describe}"
    else
      let some impl := p.native? | throw s!"missing native contract for `{n}`"
      let .standard symbol := e.kind | throw s!"missing primitive implementation of `{n}`"
      let runtime := e.op.bind PrimOp.sym? == some symbol
      let supported : Bool := match impl with
        | .wrapper expected =>
          expected == symbol && !e.foreign && match index with
          | some i => e.params[i]?.any fun arg => arg.ty == .obj && arg.poly == p.target.endpoint.inSlot
          | none => e.ret == .obj && e.rpoly == p.source.endpoint.inSlot
        | .int f => runtime && e.int && e.op == some (.int f)
        | .arr f elem => runtime && e.aop? == some f && elem.elemPlace.supports f
        | .slots f => runtime && e.aop? == some f
        | .arrayMark op => runtime && !e.foreign && e.op == some op
      unless supported do throw s!"unsupported native operation of `{n}`"

private def partialCall (b : Binder) (n : Name) (app : Application) : M Unit := do
  unless (← read).bodies.contains n do
    let some sig := (← read).signatures[n]? | throw s!"missing closure declaration for `{n}`"
    discard (externalFn sig app)
  let args ← boxedArgs b.fvarId 0 app.args.size (some n)
  let t ← rhs b.fvarId
  let .rhs _ _ (some call) := t.site.kind | throw s!"missing partial application of `{n}`"
  let some key := call.partial? | throw s!"missing closure key for `{n}`"
  let sym ← (← read).boxed key
  if sym.isEmpty then throw s!"empty closure symbol for `{n}`"
  let arity := key.fixed.size + key.residual.arity
  finish t b .obj (.pap n sym arity args) .localValue

private def staticRead? (ctx : Context) (s : State) (n : Name) (app : Application) (dst : Place.TL) :
    Option (ExtFn × Option Var × Var) := do
  let op ← StaticArray.operation? ctx.facts n app
  guard (op == .get || op == .get!)
  let table ← s.arrays.get? (← StaticArray.arg? n app .arr)
  guard (dst.lay == table.elem && dst.key == table.key)
  let i ← s.vars.get? (← StaticArray.arg? n app .idx)
  guard (i.type.key.isNat && i.type.lay == .obj)
  let d ← if op == .get then pure none else do
    let d ← s.vars.get? (← StaticArray.arg? n app .dflt)
    guard (d.type.lay == dst.lay && d.type.key == dst.key)
    pure (some d.x)
  let e := table.reader d.isNone
  guard (!ctx.signatures.contains e.name)
  return (e, d, i.x)

private def staticRead (b : Binder) (dst : Place.TL) (app : Application) (e : ExtFn) (d : Option Var) (i : Var) :
    M Unit := do
  for j in [:app.args.size] do
    let (_, pos) ← argument b.fvarId j
    unless pos.convention == .direct do throw s!"indirect argument of `{e.name}`"
  let t ← rhs b.fvarId
  unless t.plan?.any (fun p => p.target.physical == dst.lay) do
    throw s!"invalid static result of `{e.name}`"
  let d ← match d with
    | some x => pure x
    | none => do
      let zero := match dst.lay with
        | .f64 => Lit.f64 0
        | .f32 => Lit.f32 0
        | _ => catchall% .int dst.lay 0
      pure (← emit dst (.lit zero)).x
  modify fun s => { s with externs := s.externs.insert e.name e }
  bind b.fvarId (← emit dst (.prim e.name [.of d, .of i]))

private def floatLiteral? (s : State) (n : Name) (app : Application) (lay : Ty) : Option Lit := do
  guard ((lay == .f64 || lay == .f32) && app.extra == 0)
  let (ty, lit) ← foldFloatLiteral? n app.args fun op => do
    let .fvar x := op.arg | none
    guard (op.role == .value && op.castFrom?.isNone)
    (← s.vars[x]?).literal?
  guard (ty == lay)
  return lit

private def direct (b : Binder) (n : Name) (app : Application) : M Unit := do
  let ctx ← read
  let some sig := ctx.signatures[n]? | throw s!"missing declaration for `{n}`"
  let arity := sig.params.size
  let external := !ctx.bodies.contains n || (arity == 0 && !ctx.internalConstants.contains n)
  let start := (← get).pos
  let ext? ← if let some hint := ctx.hints[n]? then do
    modify fun s => { s with externs := s.externs.insert hint.name hint }
    pure (some hint)
  else if external then do
    let e ← externalFn sig app
    if arity == 0 && ctx.bodies.contains n && !(e.kind matches .const ..) then
      throw s!"missing global read for `{n}`"
    pure (some e)
  else pure none
  if let some ext := ext? then
    if (ext.aop? matches some .get | some .get!) && !(← get).arrays.isEmpty then
      let dst ← native b.view b.binderName
      if let some (e, d, i) := staticRead? ctx (← get) n app dst then
        staticRead b dst app e d i
        return ← checkExternal ext start
  let n := (ext?.map (·.name)).getD n
  let mut args := #[]
  let mut voids := #[]
  for param in sig.params, i in [:arity] do
    let (t, pos) ← argument b.fvarId i
    unless pos.convention == .direct && pos.passed == (param.role != .void) do
      throw s!"inconsistent direct position {i} at `{n}`"
    if !pos.passed then
      voids := voids.push i
      continue
    let j := args.size
    let mut lay ← physical param.view.storage
    if let some e := ext? then
      let some p := e.params[j]? | throw s!"missing ABI argument {i} for `{n}`"
      lay := p.ty
    let site := if let some e := ext? then Boundary.extArgSite e j
      else if param.view.storage.consumeMData.isAny then some .erased else none
    args := args.push (← operand t pos lay (.arg n j) site)
  let mut lay ← physical sig.result.storage
  if let some e := ext? then
    unless e.params.length == args.size && e.voids == voids.toList && lay.sameRep e.ret do
      throw s!"inconsistent external signature for `{n}`"
    lay := e.ret
  let e := match floatLiteral? (← get) n app lay with
    | some lit => Hpl.Expr.lit lit
    | none => if ext?.isSome then .prim n args.toList else .call n args.toList
  let tail? ← if app.extra > 0 then some <$> boxedArgs b.fvarId arity app.args.size else pure none
  let resultSite := if let some ext := ext? then Boundary.extResultSite ext
    else if sig.result.storage.consumeMData.isAny then some .erased else none
  applyResult b lay e (.result n) resultSite tail?
  if let some ext := ext? then checkExternal ext start
  if arity == 0 && app.args.isEmpty && sig.result == b.view then
    if let some table := ctx.tables[n]? then
      modify fun s => { s with arrays := s.arrays.insert b.fvarId table }

private def quotient (b : Binder) (app : Application) : M Unit := do
  unless app.args.size == 3 && app.extra == 0 && app.residual.arity == 0 do
    throw s!"invalid quotient application at {b.fvarId.name}"
  for i in [:2] do
    let (t, _) ← argument b.fvarId i
    if t.site.role == .value then throw s!"unexpected quotient index {i} at {b.fvarId.name}"
  let (t, pos) ← argument b.fvarId 2
  let x ← operand t pos .obj .localValue (some .erased)
  finish (← rhs b.fvarId) b .obj (.var x) .localValue (some .erased)

private def value (b : Binder) (v : Value) : M (Option FieldOwner) := do
  match v with
  | .lit l =>
    let (ty, lit) := literal (← read).target.bits l
    finish (← rhs b.fvarId) b ty (.lit lit) .localValue
  | .erased => finish (← rhs b.fvarId) b .obj (.lit .erased) .localValue
  | .alias x =>
    let t ← rhs b.fvarId
    if b.role == .void then finish t b .obj (.lit .erased) .localValue
    else
      let r ← lookup x
      finishWith t b r.type.lay .localValue none fun src =>
        if r.type.semantic.beq src.semantic then pure r else emit src (.var (.of r.x))
  | .requireCast x .. =>
    let r ← lookup x
    finish (← rhs b.fvarId) b r.type.lay (.var (.of r.x)) .localValue
  | .const _ app (some c) none => construct b app c
  | .const n app none none =>
    if app.residual.arity > 0 then partialCall b n app else direct b n app
  | .fvar x app => indirect b x app
  | .proj _ x f none =>
    let t ← takeSite fun
      | .projection _ base _ => x == base
      | _ => false
    checkSame t
    let r ← lookup x
    return ← project (← rhs b.fvarId) b r f true
  | .quot _ app => quotient b app
  | .proj _ _ _ (some _) | .const _ _ _ (some _) => throw s!"unlowered primitive at {b.fvarId.name}"
  return none

private def enter (sig : Signature) (join? : Option FVarId) : M (Array (Var × Place.TL)) := do
  let mut ps := #[]
  for b in sig.params, i in [:sig.params.size] do
    let t ← takeSite fun
      | .param j k x => j == join? && k == i && x == b.fvarId
      | _ => false
    checkSame t
    if b.role == .void && join?.isNone then continue
    let r := { x := ← fresh, type := ← native b.view b.binderName : Ref }
    bind b.fvarId r
    ps := ps.push (r.x, r.type)
  return ps

private def jump (id : FVarId) (app : Application) : M Hpl.Code := do
  let some j := (← get).joins[id]? | throw s!"unknown join {id.name}"
  unless app.args.size == j.params.size do throw s!"invalid jump arity for {id.name}"
  let mut args := #[]
  for param in j.params, i in [:app.args.size] do
    let (t, pos) ← argument id i
    unless pos.convention == .jump do throw s!"invalid jump argument {i} for {id.name}"
    args := args.push (← operand t pos param.lay (.join j.id i))
  checkSame (← takeSite fun
    | .jumpResult x _ => x == id
    | _ => false)
  return Hpl.Code.wrapPlainArr (← takePre) (.jmp j.id args.toList)

private def runtimeCtors? (types : TypeFacts) (head : TypeHead) : Option (Array CtorInfo) := do
  let runtime ← types.runtimeHead? head
  runtime.ctors.mapM fun n => types.ctors[n]?.map (·.layout.ctorInfo)

private def noteDiscriminant (x : Var) (ctors : Array CtorInfo) : M Unit := do
  if let some fact := Import.discriminantShape? ctors then
    modify fun s => { s with shapes := s.shapes.push (x, fact) }

private def noteCtor (x : Var) (info : CtorInfo) : M Unit := do
  let fact := ShapeFact.ctor info.cidx info.size info.usize info.ssize
  modify fun s => { s with shapes := s.shapes.push (x, fact) }

private def tagRead? (ctx : Context) (s : State) (b : Binder) (v : Value) :
    Option (Signature × Application × Ref × Array CtorInfo) := do
  let .const n app none none := v | none
  guard (app.extra == 0 && app.residual.arity == 0 && b.view.storage.consumeMData.isConstOf ``Nat)
  let #[ty, arg] := app.args | none
  guard (ty.role != .value && arg.role == .value)
  let plan ← (← ctx.transfers[s.pos + 1]?).plan?
  let port ← plan.boundary?
  guard (port.access == .tag && port.decl == n && plan.castFrom?.isNone)
  if let some e := ctx.imports[n]? then
    let .standard sym := e.kind | none
    guard (sym == port.symbol)
  let .fvar x := arg.arg | none
  let base ← s.vars[x]?
  let owner ← plan.source.endpoint.view.storage.consumeMData.getAppFn.constName?
  guard (!Import.opaqueTypes.contains owner)
  let head ← ctx.facts.types.heads[owner]?
  guard (head.ctors.size > 1 && head.impureTrivial.isNone)
  let lay ← Import.ofImpure? head.impure
  guard (base.type.lay.sameRep lay && (lay == .obj || Target.boxTagged ctx.target.bits lay))
  let ctors ← runtimeCtors? ctx.facts.types head
  guard (ctors.size == head.ctors.size)
  for c in ctors, i in [:ctors.size] do
    guard (c.cidx == i && (!lay.isScalar || !c.isRef))
  return (← ctx.signatures[n]?, app, base, ctors)

private def tagRead (b : Binder) (sig : Signature) (app : Application) (base : Ref) (ctors : Array CtorInfo) :
    M (Hpl.Code → Hpl.Code) := do
  let start := (← get).pos
  let ext ← externalFn sig app
  for i in [:app.args.size] do
    let (_, pos) ← argument b.fvarId i
    unless pos.convention == .direct do throw s!"indirect argument of `{sig.name}`"
  checkSame (← rhs b.fvarId)
  checkExternal ext start
  let dst ← native b.view b.binderName
  let x ← fresh
  bind b.fvarId { x, type := dst }
  if base.type.lay == .obj then noteDiscriminant base.x ctors
  let j ← fresh
  let arms ← ctors.toList.mapM fun c => do
    if base.type.lay == .obj then noteCtor base.x c
    let y ← fresh
    let arm := Hpl.Code.let y (.stated .natTy .obj) false (.lit (.nat c.cidx)) (.jmp j [.of y])
    return (c.cidx, arm)
  return fun k => .jp j [(x, dst)] {} k (.cases (.of base.x) arms none)

private def armFields (x : FVarId) (base : Ref) (enum grouped : Bool) (arm : Arm) : M (Nat × Option FieldOwner) := do
  let info := arm.cell.runtime.ctorInfo
  if enum then
    unless info.size == 0 && info.usize == 0 && info.ssize == 0 do
      throw s!"enumeration `{arm.cell.ctor}` has runtime fields"
  else if base.type.lay == .obj && arm.cell.impureTrivial.isNone then
    noteCtor base.x info
  let mut opened := none
  for b in arm.params, f in arm.cell.fields do
    let t ← takeSite fun
      | .arm y z _ => y == x && z == b.fvarId
      | _ => false
    let owner? ← project t b base f grouped
    opened := opened <|> owner?
  return (info.cidx, opened)

private def walk (result : Place.TL) (body : Body) : M Hpl.Code := do
  match body with
  | .let b v k =>
    if let some (sig, app, base, ctors) := tagRead? (← read) (← get) b v then
      let wrap ← tagRead b sig app base ctors
      return wrap (← walk result k)
    let opened ← value b v
    let pre ← takePre
    closeFields opened (Hpl.Code.wrapPlainArr pre (← walk result k))
  | .fun id .. => throw s!"unlifted function {id.name}"
  | .jp id sig inner k =>
    let j ← fresh
    let ps ← enter sig (some id)
    let code ← walk result inner
    modify fun s => { s with joins := s.joins.insert id ⟨j, ps.map Prod.snd⟩ }
    return .jp j ps.toList {} code (← walk result k)
  | .jmp id app => jump id app
  | .cases n x _ alts none =>
    let discr ← takeSite fun
      | .discr name y => name == n && x == y
      | _ => false
    checkSame discr
    checkSame (← takeSite fun
      | .casesResult y => x == y
      | _ => false)
    let base ← lookup x
    let some head := (← read).facts.types.heads[n]? | throw s!"missing inductive `{n}`"
    let trivial := head.impureTrivial.isSome
    let enum ← if trivial then pure false else do
      let some lay := Import.ofImpure? head.impure | throw s!"unknown discriminant for `{n}`"
      let tagged := Target.boxTagged (← read).target.bits lay
      let boxed := tagged && base.type.lay == .obj && discr.site.source.inSlot
      unless base.type.lay.sameRep lay || boxed do throw s!"invalid discriminant layout for `{n}`"
      pure lay.isScalar
    if !trivial && !enum && base.type.lay == .obj then
      if let some ctors := runtimeCtors? (← read).facts.types head then noteDiscriminant base.x ctors
    let grouped := head.ctors.size == 1
    let fields := (← get).fields
    let known := grouped && alts.size == 1 && head.ctors[0]?.any (fun ctor => fields.contains (base.x, ctor))
    let mut arms := #[]
    let mut dflt := none
    for ⟨(arm?, inner), _h⟩ in alts.attach do
      let tag? ← arm?.mapM (armFields x base enum grouped)
      let pre ← takePre
      let branch := Hpl.Code.wrapPlainArr pre (← walk result inner)
      match tag? with
      | some (tag, opened) => arms := arms.push (tag, ← closeFields opened branch)
      | none => dflt := some branch
    if trivial || known then
      match arms.toList, dflt with
      | [(_, k)], none | [], some k => return k
      | _, _ => throw s!"invalid single-constructor cases on `{n}`"
    return .cases (.of base.x) arms.toList dflt
  | .cases _ x _ _ (some _) => throw s!"unlowered cases on {x.name}"
  | .ret x =>
    let t ← takeSite fun
      | .ret y => x == y
      | _ => false
    let r ← if t.site.role == .value then lookup x else emit .erased (.lit .erased)
    let out ← adapt t r result .ret
    return Hpl.Code.wrapPlainArr (← takePre) (.ret (.of out.x))
  | .unreach _ => return .unreachable
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)

private def declaration (sig : Signature) (body : Body) : M (Except Fail Hpl.Decl) := do
  let ctx ← read
  let name := sig.name
  let attrs := (ctx.facts.abi[name]?.map (·.attrs)).getD {}
  let contract := ctx.contracts.getD name { params := sig.params.map fun p => { borrow := p.borrow, copyable := false } }
  unless contract.params.size == sig.params.size do throw s!"expected {sig.params.size} parameter contracts"
  let _ ← enter sig none
  let mut formals : Array Hpl.Decl.Param := #[]
  let mut voids := #[]
  for b in sig.params, p in contract.params, i in [:sig.params.size] do
    if b.role == .void then
      voids := voids.push i
      continue
    let r ← lookup b.fvarId
    let uncopyable := r.type.lay == .obj && !p.copyable && !r.type.key.isNat
    if uncopyable && p.mode.unique then
      let some f := p.refusal? | throw s!"missing copy contract at argument {i}"
      return .error f
    formals := formals.push { x := r.x, tl := r.type, borrowed := p.borrow, mode := Hpl.Decl.Param.declared p.mode, uncopyable }
  let ret ← native sig.result
  let retHead := sig.result.storage.consumeMData.constName?.getD .anonymous
  let code ← walk ret body
  unless (← get).pos == ctx.transfers.size && (← get).pre.isEmpty do throw "unconsumed transfers or bindings"
  if attrs.init then throw "unexpected executable body for IO-filled global"
  let once := ctx.internalConstants.contains name
  if once && (!sig.params.isEmpty || attrs.isLocal || attrs.isExtern || sig.result.role != .value) then
    throw s!"invalid internal constant `{name}`"
  return .ok {
    name, formals := formals.toList, ret, retHead, body := code
    rmode := contract.result, voids := voids.toList
    once, global := if sig.params.isEmpty && !once then some .value else none
    nonblocking := attrs.nonblocking, cold := ctx.cold, noAlloc := attrs.noAlloc, fused := attrs.fused
    shapes := (← get).shapes.toList }

private def run (ctx : Context) (sig : Signature) (body : Body) : Except String (Except Fail Emitted) := do
  let witnesses ← body.witnesses ctx.facts.types sig
  let (result, s) ← ((declaration sig body).run ctx).run {}
  let decl ← match result with
    | .ok d => pure d
    | .error f => return .error f
  let vars := s.vars.fold (fun m k r => m.insert k r.x) ({} : Std.HashMap FVarId Var)
  let joins := s.joins.fold (fun m k j => m.insert k j.id) ({} : Std.HashMap FVarId JoinId)
  let externs := s.externs.values.toArray.qsort (fun a b => a.name.quickLt b.name)
  return .ok { decl, witnesses, vars, joins, transfers := ctx.transfers, externs }

def initialized (cfg : Config) (sig : Signature) : Except String Emitted := do
  let name := sig.name
  let some contract := cfg.contracts[name]? | throw s!"missing contract of IO-filled global `{name}`"
  unless contract.params.isEmpty && sig.params.isEmpty && sig.result.role == .value do
    throw s!"invalid IO-filled global signature of `{name}`"
  let ret ← statedWith cfg.facts sig.result (← cfg.facts.physical sig.result.storage)
  let decl : Hpl.Decl := {
    name, formals := [], ret, retHead := sig.result.storage.consumeMData.constName?.getD .anonymous
    body := .unreachable, rmode := contract.result, global := some .init }
  return { decl, witnesses := {}, vars := {}, joins := {}, transfers := #[], externs := #[] }

end Emit

private def SiteAnalysis.foldResults (a : SiteAnalysis) (cfg : Emit.Config) (names : Array Name) (init : α)
    (step : α → Name → Except Fail Emit.Emitted → Except String α) : Except String α := do
  let p := a.program
  let facts := { Transport.Facts.ofInput p.input with
    data := cfg.facts.data, layouts := cfg.facts.layouts, nested? := cfg.facts.nested?,
    images := cfg.facts.images, cffi := cfg.facts.cffi }
  let some ev := facts.nested? | throw "missing layout evidence for IR emission"
  unless ev.cx.tgt == cfg.target.layout do throw "target disagrees with the layout table"
  let mut hints : Std.HashMap Name ExtFn := {}
  for d in p.input.base.decls do
    unless d.linked == cfg.imports.contains d.decl.name do
      throw s!"inconsistent typed import of `{d.decl.name}`"
    let n := d.decl.name
    if facts.abi[n]?.any (·.attrs.unlikely) then
      let some sig := p.signatures[n]? | throw s!"missing signature of `{n}`"
      let ps ← sig.params.toList.mapM fun p => do
        let ty ← facts.physical p.view.storage
        return some { ty, borrow := p.borrow, erased := p.role != .value : ExtParam }
      let e ← Import.unlikelyFn n (some d.decl) ps (← facts.physical sig.result.storage)
      let keys ← sig.params.toList.mapM fun p => facts.runtimeKey p.view.storage
      let key ← facts.runtimeKey sig.result.storage
      let name := Name.str n "_hpl_unlikely"
      if p.signatures.contains name then throw s!"unlikely primitive `{name}` conflicts with a declaration"
      hints := hints.insert n { e with name, keys := some (keys, key) }
  let mut selected : NameSet := {}
  for n in names do
    if selected.contains n then throw s!"duplicate requested declaration `{n}`"
    selected := selected.insert n
  let tables := StaticArray.tables p facts cfg.target.bits
  names.foldlM (init := init) fun acc n => do
    let sites ← a.sitesOf n
    let result := do
      let some body := p.bodies[n]? | throw "missing lifted body"
      let some sig := p.signatures[n]? | throw "missing signature"
      let transfers ← sites.mapM fun (site : Site) => do
        let plan? ← (site.plan facts).mapError fun e => s!"{site.kind.describe}: {e}"
        return { site, plan? : Emit.Transfer }
      let source := p.specializations.getD n n
      let cold := facts.abi[source]?.any fun (entry : AbiEntry) => entry.attrs.cold
      let ctx : Emit.Context := { cfg with
        facts, tables, bodies := p.bodies, cold, hints
        internalConstants := p.internalConstants, signatures := p.signatures, transfers }
      Emit.run ctx sig body
    step acc n <| match result with
      | .ok r => r
      | .error e => .error (.cannot (toString n) e)

def SiteAnalysis.foldEmitted (a : SiteAnalysis) (cfg : Emit.Config) (names : Array Name) (init : α)
    (step : α → Name → Except String Emit.Emitted → Except String α) : Except String α :=
  a.foldResults cfg names init fun acc n r => step acc n (r.mapError fun
    | .cannot fn why => s!"`{fn}`: {why}"
    | f => f.text)

abbrev Refusals := Array (Name × Fail)

def SiteAnalysis.emitDecls (a : SiteAnalysis) (cfg : Emit.Config) (names : Array Name) :
    Except String (Except Refusals (Array Emit.Emitted)) := do
  let (out, bad) ← a.foldResults cfg names (#[], #[]) fun (out, bad) n r =>
    match r with
    | .ok d => pure (out.push d, bad)
    | .error f => pure (out, bad.push (n, f))
  return if bad.isEmpty then .ok out else .error bad

end Hpl.Typed
