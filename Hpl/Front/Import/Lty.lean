module

import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.LCNF.ToImpureType
public import Hpl.Front.Shape
public import Lean.Compiler.LCNF.MonoTypes
import Leaner.Annot.CLayout
import Hpl.Front.LeanWf
import Hpl.Front.LcnfWalk
public import Hpl.Front.Import.Ty
import Lean.Compiler.LCNF.PhaseExt
public import Hpl.Front.Import.Ask

open Leaner

public section

open Lean Compiler.LCNF

namespace Hpl.Import

def levelNat? (u : Lean.Level) : Option Nat := if u.hasParam || u.hasMVar then none else u.toNat

def mdataText? (e b : Lean.Expr) : Option String :=
  let s := toString e
  let pre := "[mdata "
  let suf := " " ++ toString b ++ "]"
  if s.startsWith pre && s.endsWith suf && pre.length + suf.length ≤ s.length then
    some (String.ofList ((s.toList.drop pre.length).take (s.length - pre.length - suf.length)))
  else none

def leanTypeOf? : Lean.Expr → Option Ty.Lean
  | e@(.const n us) => match us.mapM levelNat? with
    | some ls => some (.app n ls [])
    | none => some (.other (toString e))
  | .app f a => do let (h, us, as) ← spine f; some (.app h us (as ++ [← leanTypeOf? a]))
  | .lit (.natVal n) => some (.nat n)
  | .fvar ⟨.num `_hpl_ph i⟩ => some (.var i)
  | e@(.lit (.strVal _)) | e@(.sort _) | e@(.bvar _) | e@(.fvar _) => some (.other (toString e))
  | .forallE _ d b _ => if b.hasLooseBVars then none else do some (.arrow (← leanTypeOf? d) (← leanTypeOf? b))
  | e@(.mdata _ b) => do some (.mdata (← mdataText? e b) (← leanTypeOf? b))
  | _ => none
termination_by e => (sizeOf e, 0)
where
  spine : Lean.Expr → Option (Lean.Name × List Nat × List Ty.Lean)
    | .app f a => do let (h, us, as) ← spine f; some (h, us, as ++ [← leanTypeOf? a])
    | .const n us => do some (n, ← us.mapM levelNat?, [])
    | _ => none
  termination_by e => (sizeOf e, 1)

def _root_.Hpl.Ty.Lean.ofExpr (t : Lean.Expr) : Ty.Lean := (leanTypeOf? t).getD (.other (toString t))

def mirrorsInductive (iv impl : InductiveVal) : Bool :=
  impl.numParams == iv.numParams && impl.numIndices == iv.numIndices &&
    impl.levelParams.length == iv.levelParams.length && impl.ctors == iv.ctors.map (· ++ `_impl)

def runtimeInductive? (c : Name) : LeanM (Option InductiveVal) := do
  let some (.inductInfo iv) ← constOf? c | return none
  if (← attrsOf (mkCasesOnName c)).implementedBy.isNone then return iv
  let some (.inductInfo impl) ← constOf? (c ++ `_impl) | return none
  unless mirrorsInductive iv impl do return none
  return impl

private def runtimeHead (c : Name) : LeanM Name := do
  match c with
  | .str source "_impl" => return if (← runtimeInductive? source).any (·.name == c) then source else c
  | _ => return c

private def runtimeAlias? (d : DefinitionVal) (t : Lean.Expr) (us : List Level) : LeanM (Option Lean.Expr) := do
  unless d.type.getForallBody.isSort && d.type.getForallArity == t.getAppNumArgs &&
      d.levelParams.length == us.length && us.all (fun l => (levelNat? l).isSome) do return none
  let h ← lcnfTypeOf t.getAppFn
  let u := h.beta t.getAppArgs
  let root := u.getAppFn
  if u == t || root.isConstOf ``lcAny || root.isConstOf ``lcErased then return none
  if root.isConst || Shape.isPlaceholder u || u.isForall then return some u
  return none

private def runtimeType (t : Lean.Expr) (fuel : Nat) : LeanM Lean.Expr := do
  let fuel + 1 := fuel | throwMsg m!"leaner: recursion depth exceeded in runtime type of `{t}`"
  match t with
  | .forallE n d b bi => return .forallE n (← runtimeType d fuel) (← runtimeType b fuel) bi
  | .mdata _ b => runtimeType b fuel
  | _ =>
    let .const c us := t.getAppFn | return t
    match ← constOf? c with
    | some (.defnInfo d) =>
      if let some u ← runtimeAlias? d t us then
        return ← runtimeType u fuel
    | some (.inductInfo _) =>
      if let some info ← trivialImpure? c then
        let ctorType ← baseTypeOf info.ctorName []
        let fields := getParamTypes (← instForall ctorType t.getAppArgs[*...info.numParams])
        let some ft := fields[info.fieldIdx]? | throwMsg m!"leaner: missing live field of `{t}`"
        return ← runtimeType (← Shape.ofType ft) fuel
    | _ => pure ()
    let head ← runtimeHead c
    let f := if head == c then t.getAppFn else mkConst head us
    if t.isConst then return f
    return mkAppN f (← t.getAppArgs.mapM (runtimeType · fuel))

def runtimeKey (t : Lean.Expr) : LeanM Ty.Lean := do
  return Ty.Lean.ofExpr (← runtimeType t defaultMaxRecDepth)

def tyVar (i : Nat) : FVarId := ⟨.num `_hpl_tv i⟩

def tyKind : Lean.Expr → Nat → Option Nat
  | .forallE _ _ b _, k => tyKind b (k + 1)
  | .sort _, k => some k
  | .mdata _ b, k => tyKind b k
  | _, _ => none

def tyKinds (type : Lean.Expr) (n : Nat) : List (Option Nat) :=
  match n, type with
  | n + 1, .forallE _ d b _ => tyKind d 0 :: tyKinds b n
  | _, _ => []

structure LtyTables where
  ldata : Std.HashMap Name Place.LData := {}
  linst : Std.HashMap Ty.Lean Place.LTy := {}
  deriving Inhabited

namespace Lty

structure Data where
  kinds : List (Option Nat)
  ctors : Array (Array (Slot × Lean.Expr))

inductive Head where
  | scalar
  | opaqueType
  | trivial (arity : Nat) (field monoField : Lean.Expr)
  | data (decl : Data)

structure State where
  heads : PersistentHashMap Name Head := {}
  pending : List (Name × Data) := []
  collectInstances : Bool := true
  instances : List Lean.Expr := []
  mono : PersistentExprStructMap Place.LTy := {}
  shapes : PersistentExprStructMap Lean.Expr := {}
  ldata : PersistentHashMap Name Place.LData := {}
  deriving Inhabited

def fields (n : Name) (arity : Nat) (type : Lean.Expr) : Except String (Array Lean.Expr) := do
  let mut t := type
  for i in [:arity] do
    let .forallE _ _ b _ := t.headBeta | throw s!"missing parameter {i} of `{n}`"
    t := b.instantiate1 (Shape.placeholder i)
  return getParamTypes t

def dataHead (kinds : List (Option Nat)) (ctors : Array (Name × Lean.Expr × CtorLayout)) :
    Except String Head := do
  let mut rows := #[]
  for (name, type, ⟨info, layout⟩) in ctors do
    let fs ← fields name kinds.length type
    unless info.cidx == rows.size && fs.size == layout.size do
      throw s!"inconsistent constructor layout for `{name}`"
    let mut row := #[]
    for (fi, ft) in layout.zip fs do
      if fi.spillDepth > 0 then throw s!"spill fields in `{name}`"
      let some s := ctorSlot info fi | continue
      if s matches .scalar _ _ none then throw s!"unknown scalar field type in `{name}`"
      row := row.push (s.fill .u8, ft)
    rows := rows.push row
  return .data { kinds, ctors := rows }

def instantiate (t : Lean.Expr) (args : Array Lean.Expr) : Lean.Expr :=
  t.replace fun
    | .fvar ⟨.num `_hpl_ph i⟩ => args[i]?
    | _ => none

private inductive Work where
  | visit (stk : List FVarId) (t : Lean.Expr)
  | value (v : Place.LTy)
  | build (count : Nat) (f : List Place.LTy → Place.LTy)
  | record (t : Lean.Expr)

variable {m : Type → Type} [Monad m] [MonadStateOf State m] [MonadExceptOf Err m]

private def readHead (load : Name → m Head) (c : Name) : m Head := do
  if let some h := (← get).heads.find? c then return h
  let h ← load c
  modify fun s => { s with heads := s.heads.insert c h }
  return h

private def project (load : Name → m Head) (mono : Bool) (stk : List FVarId) (t : Lean.Expr) :
    m Place.LTy := do
  let mut todo := [Work.visit stk t]
  let mut values : Array Place.LTy := #[]
  while let item :: rest := todo do
    todo := rest
    match item with
    | .value v => values := values.push v
    | .build n f =>
      let start := values.size - n
      let v := f (values.extract start values.size).toList
      values := (values.shrink start).push v
    | .record e =>
      let v := values.back!
      modify fun s => { s with instances := e :: s.instances, mono := s.mono.insert e v }
    | .visit ids t =>
      let e := t.consumeMData.headBeta.consumeMData
      let record := mono && ids.isEmpty && (← get).collectInstances
      if record then
        if let some v := (← get).mono.find? e then
          values := values.push v
          continue
      if e.isForall then
        let mut b := e
        let mut params := #[]
        while let .forallE _ d body _ := b do
          if body.hasLooseBVars then break
          params := params.push (Work.visit ids d)
          b := body.headBeta.consumeMData
        if b.isForall then values := values.push .closure
        else
          let arity := params.size
          todo := params.toList ++ .visit ids b ::
            .build (arity + 1) (fun vs => Place.LTy.arrow (vs.take arity) vs.getLast!) :: todo
        continue
      let args := e.getAppArgs
      let f := e.getAppFn
      if let .fvar x := f then
        if let some i := ids.idxOf? x then
          todo := args.toList.map (.visit ids ·) ++ .build args.size (.var i) :: todo
        else values := values.push .any
        continue
      let .const c _ := f | values := values.push .any; continue
      if c == ``lcErased || c == ``lcVoid then values := values.push .scalar; continue
      if c == ``lcAny || c == ``NonScalar || c == ``PNonScalar then values := values.push .any; continue
      if [``Nat, ``Int, ``String, ``ByteArray, ``FloatArray].contains c then values := values.push .leaf; continue
      if e.isAppOfArity ``Array 1 then
        todo := .visit ids e.appArg! :: .build 1 (fun vs => .array vs.head!) :: todo
        continue
      match ← readHead load c with
      | .scalar => values := values.push .scalar
      | .opaqueType => values := values.push .any
      | .trivial arity field monoField =>
        if args.size != arity then values := values.push .any
        else todo := .visit ids (instantiate (if mono then monoField else field) args) :: todo
      | .data decl =>
        if args.size != decl.kinds.length then values := values.push .any; continue
        unless (← get).ldata.contains c do
          modify fun s => { s with pending := (c, decl) :: s.pending }
        if record then todo := .record e :: todo
        todo := .build args.size (.data c.toString) :: todo
        for (a, k) in (args.toList.zip decl.kinds).reverse do
          match k with
          | none => todo := .value .scalar :: todo
          | some 0 => todo := .visit ids a :: todo
          | some k =>
            todo := .build 1 (fun vs => .lam k (if mono then vs.head!.shift k 0 else vs.head!)) :: todo
            if mono then todo := .visit ids a :: todo
            else
              let xs := (List.range k).map fun j => tyVar (ids.length + j)
              todo := .visit (xs ++ ids) (mkAppN a (xs.map Lean.Expr.fvar).toArray) :: todo
  let #[v] := values | throwMsg "leaner: malformed place type"
  return v

def derive (load : Name → m Head) (mono : Bool) (stk : List FVarId) (t : Lean.Expr) : m Place.LTy := do
  let v ← project load mono stk t
  while let (name, decl) :: rest := (← get).pending do
    modify fun s => { s with pending := rest }
    if (← get).ldata.contains name then continue
    let ids := (List.range decl.kinds.length).map fun i => (Shape.placeholder i).fvarId!
    let ctors ← decl.ctors.mapM fun row => do
      let fields ← row.mapM fun (lean, ft) => do
        let ty ← if lean matches .obj .. then project load false ids ft else pure .scalar
        return { lean, ty : Place.LField }
      return fields.toList
    let d : Place.LData := { name := name.toString, params := decl.kinds.map (·.getD 0), ctors := ctors.toList }
    modify fun s => { s with ldata := s.ldata.insert name d }
  return v

end Lty

abbrev LtyM := ExceptT Err (StateT Lty.State Ask)

private def loadLtyHead (c : Name) : LtyM Lty.Head := do
  if isScalarImpure (← nameImpure c) then return .scalar
  if opaqueTypes.contains c then return .opaqueType
  let some (.inductInfo iv) ← constOf? c | return .opaqueType
  if ← implCellsF iv then return .opaqueType
  if let some info ← trivialImpure? c then
    let fs ← ofExcept <| Lty.fields info.ctorName info.numParams (← baseTypeOf info.ctorName [])
    let some ft := fs[info.fieldIdx]? | throwMsg m!"leaner: missing live field of `{c}`"
    return .trivial info.numParams ft (← Shape.ofType ft)
  let ctors ← iv.ctors.toArray.mapM fun ctor => do
    return (ctor, ← baseTypeOf ctor [], ← ctorLayout ctor)
  ofExcept <| Lty.dataHead (tyKinds iv.type iv.numParams) ctors
where
  ofExcept {α} (x : Except String α) : LtyM α := match x with
    | .ok a => pure a
    | .error e => throwMsg m!"leaner: {e}"

private def fieldShape (ft : Lean.Expr) : LtyM Lean.Expr := do
  if let some t := (← get).shapes.find? ft then return t
  let t ← Shape.ofType ft
  modify fun s => { s with shapes := s.shapes.insert ft t }
  return t

private def ltyAt (mono : Bool) (ids : List FVarId) (t : Lean.Expr) : LtyM Place.LTy := do
  let result ← Lty.derive loadLtyHead mono ids t
  while let e :: rest := (← get).instances do
    modify fun s => { s with instances := rest }
    let f := e.getAppFn
    let some (.data d) := (← get).heads.find? f.constName! | throwMsg m!"leaner: missing place declaration for {e}"
    let args := e.getAppArgs
    for row in d.ctors do
      for (slot, ft) in row do
        if slot matches .obj .. then
          let shape ← fieldShape ft
          discard <| Lty.derive loadLtyHead true [] (Lty.instantiate shape args)
    if args.any fun a => !a.isConstOf ``lcAny then
      discard <| Lty.derive loadLtyHead true [] (mkAppN f (args.map fun _ => anyExpr))
  return result

def ltyOf (t : Lean.Expr) : LtyM Place.LTy := ltyAt true [] t

def lsigBinders (t : Lean.Expr) (n : Nat) : LtyM (Option (List Nat × List Place.LTy × Place.LTy)) := do
  let mut t := t
  let mut ids : List FVarId := []
  let mut kinds : List Nat := []
  let mut ps : List Place.LTy := []
  for i in [0:n] do
    let t' := t.headBeta.consumeMData
    let t' ← if t'.isForall then pure t' else whnfOf t'
    let .forallE _ d b _ := t' | return none
    match tyKind d 0 with
    | some k =>
      let x := tyVar ids.length
      ids := ids ++ [x]
      kinds := kinds ++ [k]
      ps := ps ++ [.any]
      t := b.instantiate1 (.fvar x)
    | none =>
      ps := ps ++ [← ltyAt false ids d]
      t := b.instantiate1 (.fvar ⟨.num `_hpl_val i⟩)
  return some (kinds, ps, ← ltyAt false ids t)

def redArgs (f : Name) (c : Compiler.LCNF.Code .pure) : Option (Array (Compiler.LCNF.Arg .pure)) :=
  Lcnf.walk (ρ := Unit) (fun _ _ fc => match fc with
    | .let d k => match d.value with
      | .const g _ args => if g == f then some args else k ()
      | _ => k ()
    | .fun .. | .jp .. | .jmp .. | .cases .. | .ret _ | .unreach _ => none) () c

def lsigMono (f : Name) (n : Nat) : LtyM (Option (List Nat × List Place.LTy × Place.LTy)) := do
  let some d ← monoPub? f | return none
  unless d.params.size == n do return none
  let mut t := d.type
  for _ in [0:n] do
    let .forallE _ _ b _ := t | return none
    t := b
  if t.hasLooseBVars then return none
  return some ([], ← d.params.toList.mapM (ltyOf ·.type), ← ltyOf t)

def originOf? (f : Name) (priv := false) : LeanM (Option Prim.Origin) := do
  let some p := Prim.redArgOf? f | return none
  let some pd ← if priv then monoPriv? p else monoPub? p | return none
  let .code body := pd.value | return none
  let some args := redArgs f body | return none
  return some { base := p, pos := args.toList.map fun
    | .fvar x => pd.params.findIdx? (·.fvarId == x)
    | _ => none }

def lsigPoly (f : Name) (n : Nat) : LtyM (Option (List Nat × List Place.LTy × Place.LTy)) := do
  if Prim.isRedArg f then
    let some o ← originOf? f | return none
    let some pd ← monoPub? o.base | return none
    let some type ← baseType? o.base | return none
    let some (kinds, ps, r) ← lsigBinders type pd.params.size | return none
    unless o.pos.length == n do return none
    return some (kinds, o.pos.map fun i => (i.bind (ps[·]?)).getD .any, r)
  let some type ← baseType? f | return none
  lsigBinders type n
where
  baseType? (name : Name) : LtyM (Option Lean.Expr) := do
    try return some (← baseTypeOf name []) catch _ => return none

def lsigOf (f : Name) (n : Nat) : LtyM (Option (List Nat × List Place.LTy × Place.LTy)) := do
  match ← lsigPoly f n with
  | some r => return some r
  | none => lsigMono f n

def envBase (env : Environment) : Nat → Name → Option ConstantInfo
  | 0, _ => none
  | k + 1, n =>
    match env.find? n with
    | some ci => some ci
    | none =>
      match n with
      | .str p _ | .num p _ => envBase env k p
      | .anonymous => none

def unsafeOrigin (env : Environment) (n : Name) : Bool :=
  ((envBase env 16 ((Prim.specOf? n).getD n)).map (·.isUnsafe)).getD false

def dataOf? (c : Name) : LeanM (Option Ty.Data) := do
  let some iv ← runtimeInductive? c | return none
  try
    let mut ctors : Array (List (Slot × Ty.Lean)) := #[]
    for ctor in iv.ctors do
      let ⟨info, layout⟩ ← ctorLayout ctor
      let some (_, _, fts) ← Shape.fieldTemplate ctor | return none
      unless fts.size == layout.size && info.cidx == ctors.size do return none
      let mut fs : Array (Slot × Ty.Lean) := #[]
      for (fi, ft) in layout.zip fts do
        let k ← runtimeKey ft
        let some s := ctorSlot info fi | continue
        fs := fs.push (s.fill .u8, k)
      ctors := ctors.push fs.toList
    return some { head := c, arity := iv.numParams + iv.numIndices, ctors := ctors.toList }
  catch _ => return none

def keyDataOf (ks : List Ty.Lean) : LeanM (List Ty.Data) := do
  let mut todo : Array Name := (Ty.Lean.headsOf ks).toArray
  let mut seen : NameSet := {}
  let mut out : Array Ty.Data := #[]
  while true do
    let some h := todo.back? | break
    todo := todo.pop
    if seen.contains h then continue
    seen := seen.insert h
    let some d ← dataOf? h | continue
    if (← trivialImpure? h).isSome then continue
    out := out.push d
    for fs in d.ctors do
      for (_, t) in fs do todo := todo ++ t.heads.toArray
  return out.toList.mergeSort fun a b => a.head.toString ≤ b.head.toString

def LtyTables.merge (a : LtyTables) (b : Lty.State) : Except Err LtyTables := do
  let mut ldata := a.ldata
  for (n, d) in b.ldata do
    if let some old := ldata[n]? then
      unless old == d do throwMsg m!"leaner: conflicting place declarations for `{n}`"
    else ldata := ldata.insert n d
  let mut linst := a.linst
  for (e, t) in b.mono do
    let k := Ty.Lean.ofExpr e.val
    if let some old := linst[k]? then
      unless old == t do throwMsg m!"leaner: conflicting places for {k.render}"
    else linst := linst.insert k t
  return { ldata, linst }

def ldataList (rows : List Place.LData) : List Place.LData :=
  rows.mergeSort fun a b => a.name ≤ b.name

def localMonos : CoreM (Array (Compiler.LCNF.Decl .pure)) := do
  (← getLocalImpureDecls).filterMapM fun n => getMonoDecl? n

def cScalar? (t : Lean.Expr) : Option (Ty × Bool) :=
  match t with
  | .const n [] =>
    if n == ``UInt8 then some (.u8, false) else if n == ``UInt16 then some (.u16, false)
    else if n == ``UInt32 then some (.u32, false) else if n == ``UInt64 then some (.u64, false)
    else if n == ``USize then some (.usize, false)
    else if n == ``Int8 then some (.u8, true) else if n == ``Int16 then some (.u16, true)
    else if n == ``Int32 then some (.u32, true) else if n == ``Int64 then some (.u64, true)
    else if n == ``Float then some (.f64, false) else if n == ``Float32 then some (.f32, false)
    else if n == ``Bool then some (.bool, false) else if n == ``Char then some (.u32, false)
    else if n == ``Leaner.CPtr then some (.usize, false)
    else none
  | _ => none

def cTypesNote := "UInt8..UInt64, Int8..Int64, USize, Leaner.CPtr, Float, Float32, Bool, Char or a @[c_layout] structure"

end Hpl.Import
