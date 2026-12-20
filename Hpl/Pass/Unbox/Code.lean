module

public import Hpl.Pass.Unbox.Conv
import Hpl.Pass.Layout
import Hpl.Front.Fresh
import Hpl.Pass.ClosureGuard
import Hpl.Front.Rep
import Hpl.Spec.Layout
public import Hpl.Front.PrimSym
import Hpl.Front.IR.Names

public section

namespace Hpl.Unbox

open Std

def orBind (a : M (Option Bound)) (b : M Bound) : M Bound := do
  match ← a with
  | some r => pure r
  | none => b

def argumentKeys (site : Thunk String) (xs : List Operand) (ps : List Ty.Lean) (r : Ty.Lean) (res : Option Ty.Lean) : M (List Ty.Lean) := do
  let st ← get
  let args := xs.map fun a =>
    let y := (st.ren.getD a.var a).var
    if (st.defs[y]?.bind Placeholder.of?).isSome then none else st.keys[y]?.filter Ty.Lean.explicit
  let some ts := Ty.Lean.substitution? ps r args res true
    | throw (.check s!"leaner: unbox: inconsistent type arguments for {site.get} in `{(← read).decl}`: {repr args} → {repr res} against {repr ps} → {r}")
  return if ts.isEmpty then ps else ps.map (·.inst ts)

def applicationParams {α : Type} (arity : Option Nat) (voids : List Nat) (ps : List α) (void : α) : List α :=
  match arity with
  | some n => if voids.isEmpty then ps else
      match ClosureGuard.slots? voids n ps with
      | some slots => slots.map (·.getD void)
      | none => ps
  | none => ps

def extKeys (x : Var) (f : Lean.Name) (ext : Option ExtFn) (xs : List Operand) (arity : Option Nat := none) : M (List Ty.Lean) := do
  let cx ← read
  let some ((ps, r), vs) := (cx.keys f).orElse fun _ => ext.bind fun e => e.keys.map (·, e.voids) | return []
  let ps := applicationParams arity vs ps .erasedTy
  let supplied := xs.length
  let remaining := ps.drop supplied
  let result ← match arity with
    | some _ => pure (.arrows remaining r)
    | none => do
      unless remaining.isEmpty || ext.any (fun e =>
          e.params.length == ps.length && (e.params.drop supplied).all (·.erased)) do
        throw (.check s!"leaner: unbox: missing arguments for `{f}` in `{cx.decl}`")
      pure r
  argumentKeys s!"`{f}`" xs (ps.take supplied) result (← get).keys[x]?

def callKeys (x : Var) (f : Lean.Name) (xs : List Operand) (arity : Option Nat := none) : M (List Ty.Lean) := do
  extKeys x f (← read).exts[f]? xs arity

def fieldSite (owner : Option Ty.Lean) (param : Bool) : Option Boundary.Site :=
  if owner.any (·.leanOnly) then some .taskPayload else if param then some .erased else none

def ctorArg (owner : Option Ty.Lean) (lay : Ty) (c : Nat) (s : Slot) (a : Operand) (t : Ty) (param : Bool) : M Operand := do
  let D := (← read).datas
  let key := owner.bind (D.keyAt · (some c) s lay)
  asTyOp a t (.field c s) key (fieldSite owner param)

def operandKey? (st : St) (a : Operand) : Option Ty.Lean :=
  let k := st.keys[a.var]?
  let r := st.ren[a.var]?.bind (st.keys[·.var]?)
  match k, r with
  | some t, some u => (t.mergeEvidence? u).or k
  | _, _ => k.or r

def arrayResultKey? (st : St) (op : AOp) (args : List Operand) : Option Ty.Lean := do
  let source := (op.arrayArg.bind (args[·]?)).bind (operandKey? st)
  match op with
  | .size => some .natTy
  | .usize => some .usizeTy
  | .small _ => some .boolTy
  | .get! | .get | .uget | .getBor | .getBor! | .ugetBor => source.bind (·.elem?)
  | .set | .set! | .uset | .swap | .swapIfInBounds | .reverse => source
  | .append | .pop | .push | .shrink | .extract =>
    let k ← (source.bind (·.elem?)).orElse fun _ =>
      if op == .append then (args[1]?.bind (operandKey? st)).bind (·.elem?) else none
    some (.app ``Array [] [k])
  | .replicate =>
    let a ← args[1]?
    guard (st.defs[(st.ren.getD a.var a).var]?.bind Placeholder.of?).isNone
    let k ← (operandKey? st a).filter Ty.Lean.explicit
    some (.app ``Array [] [k])
  | .mkEmpty => none

def opResultKey? (st : St) (ext : ExtFn) (xs : List Operand) : Option Ty.Lean :=
  let args := (xs.zip ext.params).filter (!·.2.erased) |>.map (·.1)
  if isCopy ext.name || ext.standardOp? == some (.propagateMark .arr) then
    args.getLast?.bind (operandKey? st)
  else match ext.op with
    | some (.arr .arr op) => arrayResultKey? st op args
    | some (.markLinear _) | some (.setIfInBounds _) => args.head?.bind (operandKey? st)
    | _ => none

def binderKey? (cx : Ctx) (st : St) : Expr → Option Ty.Lean
  | .prim f xs => cx.exts[f]?.bind (opResultKey? st · xs)
  | .proj s a => do
    let k ← operandKey? st a
    let v := (st.ren.getD a.var a).var
    let lay := st.tys.getD v .obj
    let tag := match lay with
      | .struct _ r => some r.cidx
      | _ => catchall% st.ctorOf[v]?
    cx.datas.keyAt k tag s lay
  | _ => catchall% none

def refineCoercion? (st : St) (t : Place.TL) (e : Expr) : Option (Place.TL × Expr) := do
  let .conv c v := e | none
  let (src, dst) ← match c.kind t.key with
    | .box => some (c.held, Ty.obj)
    | .unbox => some (Ty.obj, c.held)
    | .rebox | .natBox | .natSmall | .retag | .reshape => none
  let actual := st.ren.getD v.var v
  let key ← st.keys[actual.var]?
  guard (key != t.key && t.key != .erasedTy && key != .erasedTy)
  let merged ← t.key.mergeEvidence? key
  guard (t.lay.sameStorage dst && c.matchesCoercion t.key src dst)
  guard (v.cast.isNone && actual.cast.isNone && key.explicit && merged == key)
  return (t.withKey key, .conv c v)

def refinedBinder? (cx : Ctx) (st : St) (t : Place.TL) (e : Expr) : Option (Place.TL × Expr) :=
  match e with
  | .conv .. => refineCoercion? st t e
  | .prim .. | .proj .. => do
    let key := t.key.refineRead (binderKey? cx st e)
    guard (key != t.key)
    return (t.withKey key, e)
  | _ => catchall% none

def refineBinder (x : Var) (t : Place.TL) (e : Expr) : M (Place.TL × Expr) := do
  let some (t', e') := refinedBinder? (← read) (← get) t e | return (t, e)
  modify fun s => { s with keys := s.keys.insert x t'.key }
  return (t', e')

def elementArg (x : Var) (a : Option Operand) (op : AOp) (pos : Nat) (v : Operand) (t : Ty) : M Operand := do
  let st ← get
  let source := (a.bind (operandKey? st)).bind (·.elem?)
  let result := match op with
    | .get! | .getBor! => st.keys[x]?
    | _ => st.keys[x]?.bind (·.elem?)
  let expected := (result.filter Ty.Lean.explicit).or (source.filter Ty.Lean.explicit)
  if !(Ty.sameRep (← tyOf (← ren v.var)) t) && ((st.defs[← ren v.var]?).bind Placeholder.of?).isSome then
    let k ← requireKey s!"element at argument {pos} of {repr op} (x_{x})" expected
    asTyOp v t (.operation op pos) k (if t == .obj then some .erased else none)
  else asTyOp v t (.operation op pos) expected (if t == .obj then some .erased else none)

def arrayArg (x : Var) (op : AOp) (args : List Operand) (i : Nat) (v : Operand) (t : Ty) : M Operand :=
  match op, i with
  | .get!, 0 | .getBor!, 0 | .set, 2 | .set!, 2 | .uset, 2 | .push, 1 | .replicate, 1 =>
    elementArg x (op.arrayArg.bind (args[·]?)) op i v t
  | _, _ => asTyOp v t (.operation op i)

def cffiArgs (f : Lean.Name) (cargs : List CArg) (keys : List Ty.Lean) : Nat → Nat → List (Operand × ExtParam) → M (List Operand)
  | _, _, [] => pure []
  | i, j, (v, p) :: r => do
    if p.erased then
      let v' ← renOp v
      let r' ← cffiArgs f cargs keys i (j + 1) r
      pure (v' :: r')
    else
      let v' ← asTyOp v ((Boundary.Site.cffiArg cargs[i]?).lay p.ty) (.arg f j) (keys[j]?.filter Ty.Lean.explicit)
      let r' ← cffiArgs f cargs keys (i + 1) (j + 1) r
      pure (v' :: r')

inductive CtorStorage where
  | lean
  | cell (r : Rec)
  | values (tag : Option Nat) (r : Rec)

def CtorStorage.sameSlot (tag : Option Nat) (a b : Slot) : Bool :=
  if tag.isSome then a == b else a.sameAt b

def ctorStorage (lay : Ty) (x : Var) (tag : Option Nat) : M CtorStorage := do
  match lay with
  | .struct _ r =>
    if tag.any (· != r.cidx) then bug s!"constructor {tag} of {lay.show}"
    else pure (.values none r)
  | .adt n | .sum n =>
    let a ← adtInfo n
    let r ← match tag with
      | some c => do
        let some r := a.ctors.find? (·.cidx == c) | bug s!"constructor {c} of {n}"
        pure r
      | none => ctorFor x n
    if lay matches .sum _ then
      unless a.byValue && a.ctors[r.cidx]?.any (·.cidx == r.cidx) do bug s!"no layout for constructor {r.cidx} of {n}"
      return .values (some r.cidx) r
    return .cell r
  | _ => catchall% pure .lean

def letCtor (x : Var) (t : Ty) (cidx size us ss : Nat) (fs : List (Slot × Operand)) : M Bound := do
  modify fun s => { s with ctorOf := s.ctorOf.insert x cidx }
  let lay := match (← get).hints[x]? with
    | some h@(.struct ..) | some h@(.adt _) | some h@(.sum _) => h
    | _ => t
  let owner := (← get).keys[x]?
  match ← ctorStorage lay x (some cidx) with
  | .values tag r =>
    let vs ← r.fields.mapM fun (s, ft) => do
      let some (_, v) := fs.find? (fun q => CtorStorage.sameSlot tag q.1 s)
        | bug s!"field missing in {lay.show}"
      ctorArg owner lay cidx s v ft (r.paramAt s)
    bindE x t lay (match tag with | some c => .vmk c vs | none => .mk vs)
  | .cell r =>
    let fields := r.placed
    let hdr := r.place.1
    unless fields.all (fun f => Layout.slotHolds f.ours f.ty) do bug s!"a field of {lay.show} held in a slot of another layout"
    let vs ← fields.mapM fun f => do
      let some (_, v) := fs.find? (·.1 == f.lean) | bug s!"field missing in {lay.show}"
      return (f.ours, ← ctorArg owner lay cidx f.lean v f.ty f.param)
    bindE x t lay (.ctor cidx hdr.objs hdr.usize hdr.ssize vs)
  | .lean =>
    unless Layout.ctorAt (← read).adts t cidx size us ss do bug s!"a constructor bound as a {t.show}"
    let D := (← read).datas
    let fs' ← fs.mapM fun (s, v) => return (s, ← ctorArg owner lay cidx s v s.ty (owner.any (D.paramAt · (some cidx) s lay)))
    bindE x t t (.ctor cidx size us ss fs')

def sharedField? (lay : Ty) (y : Var) (s : Slot) : M (Option Rec.Field) := do
  let .adt n := lay | return none
  if (← get).ctorOf.contains y then return none
  let fs := (← adtInfo n).ctors.filterMap fun r => r.placed.find? (·.lean == s)
  match fs with
  | f :: rest => return if rest.all (fun g => g.ours == f.ours && g.ty.sameStorage f.ty && g.param == f.param) then some f else none
  | [] => return none

def letProj (x : Var) (t : Ty) (s : Slot) (y : Operand) : M Bound := do
  let y' ← renOp y
  let lay ← tyOf y'.var
  let owner := operandKey? (← get) y
  let bind (ft : Ty) (param : Bool) (e : Expr) : M Bound := do
    if let some site := fieldSite owner param then
      modify fun st => { st with fieldSites := st.fieldSites.insert x site }
    bindE x t ft e
  let cell (f : Rec.Field) : M Bound :=
    if projFits f.ours f.ty then bind f.ty f.param (.proj f.ours y')
    else bug s!"field {repr f.ours} of {lay.show} read as a {f.ty.show}"
  if let some f ← sharedField? lay y'.var s then return ← cell f
  match ← ctorStorage lay y'.var none with
  | .values tag r =>
    let some i := r.fields.findIdx? (fun q => CtorStorage.sameSlot tag q.1 s)
      | bug s!"no field at {repr s} in {lay.show}"
    bind (r.fields[i]!.2) (r.paramAt s) (match tag with | some c => .vfield c i y' | none => .field i y')
  | .cell r =>
    let some f := r.placed.find? (·.lean == s) | bug s!"no field at {repr s} in {lay.show}"
    cell f
  | .lean =>
    unless projFits s t do bug s!"field {repr s} read as a {t.show}"
    let cx ← read
    if owner.all Ty.Lean.opaqueKey && (← originSite y'.var).any Boundary.Site.slot then
      let field ← keyOf x
      if ((cx.want field).or (← get).hints[x]?).any fun ft => !Ty.sameBox cx.adts cx.shaped [] ft then
        throw (.check s!"leaner: unbox: missing receiver type for field {repr s} of slot x_{y'.var} read as {field} in `{cx.decl}`")
    let D := cx.datas
    let tag := (← get).ctorOf[y'.var]?
    bind t (owner.any (D.paramAt · tag s lay)) (.proj s y')

def letBox (x : Var) (t : Ty) (c : Conv) (y : Operand) : M Bound := do
  let y' ← renOp y
  let yt ← tyOf y'.var
  let bt := c.held
  if !Ty.sameRep yt bt then bug s!"box {bt.show} of a {yt.show}"
  else bindE x t .obj (.conv c y')

def letUnbox (x : Var) (t : Ty) (c : Conv) (y : Operand) : M Bound := do
  let y' ← renOp y
  let yt ← tyOf y'.var
  let ut := c.held
  if Ty.sameRep yt ut then aliasE x y'
  else if yt == .obj then bindE x t ut (.conv c y')
  else
    bug s!"unbox {ut.show} of a {yt.show}"

def noteArg (f : Lean.Name) (v : Var) (i : Nat) : M Unit := do
  let v' ← ren v
  let t ← tyOf v'
  if ← emptyArr v' then
    modify fun s => { s with passedFn := s.passedFn.push (f, i, none) }
  else
    modify fun s => { s with argTys := s.argTys.push (f, i, v', t) }
    if f == (← read).decl && (← read).params[i]? == some v' then pure ()
    else
      let g := (← read).decl
      let ps := (← read).params
      let own := if t == .obj then ps.idxOf? v' else none
      match own with
      | some k => modify fun s => { s with fwdFn := s.fwdFn.push (f, i, g, k) }
      | none => modify fun s => { s with passedFn := s.passedFn.push (f, i, some t) }

def letCall (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) : M Bound := do
  let some (ps, r) := (← read).sigs[f]? | bug s!"no signature for `{f}`"
  for (v, i) in xs.zipIdx do noteArg f v.var i
  if xs.length != ps.length then bug s!"`{f}` called with {xs.length} arguments for {ps.length} parameters"
  else
    let keys ← callKeys x f xs
    let xs' ← (xs.zip ps).zipIdx.mapM fun ((v, p), i) => asTyOp v p (.arg f i) keys[i]?
    let f' := (← read).workers.getD f f
    bindE x t r (.call f' xs')

def litOf (y : Var) : M (Option Nat) := do
  match (← get).defs[← ren y]? with
  | some (.lit (.nat n)) | some (.lit (.int _ n)) => pure (some n)
  | none | some (.lit (.bool _)) | some (.lit (.f64 _)) | some (.lit (.f32 _)) | some (.lit (.erased)) | some (.lit (.str _)) | some (.lit (.boxed ..)) | some (.lit (.static _)) | some (.var ..) | some (.call ..) | some (.prim ..) | some (.ctor ..) | some (.proj ..) | some (.conv ..) | some (.pap ..) | some (.ap ..) | some (.arith ..) | some (.natCmp ..) | some (.mk ..) | some (.field ..) | some (.vmk ..) | some (.vfield ..) | some (.op ..) | some (.reset ..) | some (.reuse ..) | some (.wide ..) => pure none

def fieldsOf (a : Operand) (k : Nat) (e : Ty) : M (List Operand) := do
  let key ← elemKey (← keyOf a.var)
  (List.range k).mapM fun i => return .of (← emit key e (.field i a))

def fixedArg (op : AOp) (args : List Operand) : M (Option (Operand × Nat × Ty)) := do
  match op.arrayArg.bind (args[·]?) with
  | some a =>
    let a ← renOp a
    let ta ← tyOf a.var
    pure (ta.fixed?.map fun (k, e) => (a, k, e))
  | none => pure none

def fixedOp (x : Var) (t : Ty) (op : AOp) (args : List Operand) : M (Option Bound) := do
  let fa ← fixedArg op args
  let rh := ((← get).hints[x]?).bind Ty.fixed?
  match fa, op, args with
  | some (_, k, _), .size, _ => some <$> bindE x t .obj (.lit (.nat k))
  | some (_, k, _), .usize, _ => some <$> bindE x t .usize (.lit (.int .usize k))
  | some (a, k, e), .get, [_, i] | some (a, k, e), .uget, [_, i] =>
    match (← litOf i.var).filter (· < k) with
    | some c => some <$> bindE x t e (.field c a)
    | none =>
      let i' ← asTyOp i (if op == .uget then .usize else .obj) (.operation op 1)
      some <$> bindE x t e (.op (.arr op e) [a, i'])
  | some (a, k, e), .get!, [d, _, i] =>
    match (← litOf i.var).filter (· < k) with
    | some c => some <$> bindE x t e (.field c a)
    | none =>
      let d' ← arrayArg x op args 0 d e
      let i' ← asTyOp i .obj (.operation op 2)
      some <$> bindE x t e (.op (.arr op e) [d', a, i'])
  | some (a, k, e), .set, [_, i, v] | some (a, k, e), .set!, [_, i, v] | some (a, k, e), .uset, [_, i, v] =>
    let ta ← tyOf a.var
    let v' ← arrayArg x op args 2 v e
    match (← litOf i.var).filter (· < k) with
    | some c =>
      let fs ← fieldsOf a k e
      some <$> bindE x t ta (.mk (fs.set c v'))
    | none =>
      let i' ← asTyOp i (if op == .uset then .usize else .obj) (.operation op 1)
      some <$> bindE x t ta (.op (.arr op e) [a, i', v'])
  | some (a, _, e), .swap, [_, i, j] | some (a, _, e), .swapIfInBounds, [_, i, j] =>
    let ta ← tyOf a.var
    let i' ← asTyOp i .obj (.operation op 1)
    let j' ← asTyOp j .obj (.operation op 2)
    some <$> bindE x t ta (.op (.arr op e) [a, i', j'])
  | some (a, k, e), .push, [_, v] =>
    match rh with
    | some (k', e') =>
      if k' == k + 1 && e'.sameStorage e then
        let fs ← fieldsOf a k e
        let v' ← arrayArg x op args 1 v e
        some <$> bindE x t (Ty.fixed k' e') (.mk (fs ++ [v']))
      else pure none
    | none => pure none
  | some (a, k, e), .pop, [_] =>
    match rh with
    | some (k', e') =>
      if k' + 1 == k && e'.sameStorage e then
        let fs ← fieldsOf a k' e
        some <$> bindE x t (Ty.fixed k' e') (.mk fs)
      else pure none
    | none => pure none
  | none, .replicate, [_, v] =>
    match rh with
    | some (k, e) =>
      let v' ← arrayArg x op args 1 v e
      some <$> bindE x t (Ty.fixed k e) (.mk (List.replicate k v'))
    | none => pure none
  | none, .push, [a0, v] =>
    match rh with
    | some (k, e) =>
      let v' ← arrayArg x op args 1 v e
      if k == 1 then some <$> bindE x t (Ty.fixed k e) (.mk [v'])
      else
        let a ← asTyOp a0 (Ty.fixed (k - 1) e) (.operation op 0)
        let fs ← fieldsOf a (k - 1) e
        some <$> bindE x t (Ty.fixed k e) (.mk (fs ++ [v']))
    | none => pure none
  | _, _, _ => pure none

def elemOfArg (acc : Option Ty) (a : Var) : M (Option Ty) := do
  let a' ← ren a
  if acc.isNone && !(← emptyArr a') then
    let ta ← tyOf a'
    let acc := match ta with
      | .arr e => some e
      | _ => acc
    pure (match ta.fixed? with | some (_, e) => some e | none => acc)
  else pure acc

def emptyElem (arrs : List Var) : M (Option Ty) := do
  match arrs with
  | a :: _ =>
    let a' ← ren a
    match ← tyOf a' with
    | .arr e => pure (some e)
    | _ => pure none
  | [] => pure none

def primNative (x : Var) (t : Ty) (f : Lean.Name) (op : AOp) (args : List Operand) : M (Option Bound) := do
  match ← fixedOp x t op args with
  | some r => pure (some r)
  | none =>
    let arrs : List Var := (match op with
      | .append => args.take 2
      | _ => (op.arrayArg.bind (args[·]?)).toList : List Operand).map (·.var)
    let fromArg ← arrs.foldlM elemOfArg none
    let fromRes := match (← get).hints[x]? with
      | some (.arr e) => some e
      | _ => none
    let elem? := if (op.resAt .obj (.arr .obj)) matches .arr _ then fromRes.orElse fun _ => fromArg else fromArg
    let elem? ← (if elem?.isSome || !(op matches .shrink | .extract | .size | .usize) then pure elem? else emptyElem arrs : M (Option Ty))
    let elem? := elem?.filter (·.elemPlace.supports op)
    match elem? with
    | some el =>
      let tys := op.argTys el
      if tys.length == args.length then
        let args' ← (args.zip tys).zipIdx.mapM fun ((v, t), i) => arrayArg x op args i v t
        some <$> bindE x t (op.resAt el (.arr el)) (.op (.arr op el) args')
      else bug s!"`{f}` with {args.length} arguments"
    | none => pure none

def primCopy (x : Var) (t : Ty) (f : Lean.Name) (xs args : List Operand) : M (Option Bound) := do
  if copyPrim f then
    match args.getLast? with
    | some a =>
      let ra ← renOp (.of a.var)
      let ta ← tyOf ra.var
      match ta with
      | .arr el =>
        if el.holds then pure none
        else
          let xs' ← xs.zipIdx.mapM fun (v, i) => if v.var == a.var then pure (v.subst fun _ => ra) else asTyOp v .obj (.arg f i)
          some <$> bindE x t ta (.prim f xs')
      | _ => pure none
    | none => pure none
  else pure none

def primMark (x : Var) (t : Ty) (f : Lean.Name) (xs args : List Operand) (ext : ExtFn) : M (Option Bound) := do
  let some dst := (match ext.standardOp?, args with
    | some (.markLinear .arr), [dst] | some (.propagateMark .arr), [_, dst] => some dst
    | _, _ => none) | return none
  unless ext.ret == .obj && ext.params.all (fun p => p.erased || p.ty == .obj) do return none
  let result ← tyOf (← ren dst.var)
  unless result.place == .array true || (result == .obj && t == .obj) do return none
  let keys ← callKeys x f xs
  let xs' ← (xs.zip ext.params).zipIdx.mapM fun ((v, p), i) => do
    let v' ← renOp v
    if !p.erased && (← tyOf v'.var).place == .array true then pure v'
    else asTyOp v .obj (.arg f i) keys[i]?
  some <$> bindE x t result (.prim f xs')

def simdVec (zs : List (Operand × ExtParam)) (acc : Option Ty) (p : Nat) : M (Option Ty) := do
  match zs[p]? with
  | some (a, _) =>
    let aty ← tyOf (← ren a.var)
    pure (if acc.isNone && aty matches .struct .. then some aty else acc)
  | none => pure acc

def primSimd (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) (ext : ExtFn) : M (Option Bound) := do
  match Simd.info? f with
  | some si =>
    let zs := xs.zip ext.params
    let st ← si.kind.vecArgs.foldlM (simdVec zs) none
    let hx := (← get).hints[x]?
    let st := if st.isNone && si.kind.vecRes then hx.filter (· matches .struct ..) else st
    match st.filter (fun vt => match vt with | .struct n .. => Simd.vecTy? f == some n | _ => false) with
    | some vt =>
      let xs' ← zs.zipIdx.mapM fun ((v, p), i) => asTyOp v (if si.kind.vecArgs.contains i then vt else p.ty) (.arg f i)
      if si.kind.vecRes then some <$> bindE x t vt (.prim f xs')
      else if (ext.ret == .obj && t.leanObj) || Ty.sameRep ext.ret t then some <$> bindE x t t (.prim f xs')
      else bug s!"`{f}`, a {ext.ret.show}, bound as a {t.show}"
    | none => pure none
  | none => pure none

def intFlags (ins : List Bool) : List ExtParam → List Bool
  | [] => []
  | p :: ps => if p.erased then false :: intFlags ins ps else (ins.head? == some true) :: intFlags (ins.drop 1) ps

def intSignature? (ext : ExtFn) : Option (List Ty × Ty) := do
  guard ext.int
  let .standard c := ext.kind | none
  let (_, _, ins, resInt) ← intExterns.find? (·.1 == c)
  let ps := (ext.params.zip (intFlags ins ext.params)).map fun (p, i) => if i then Ty.int else p.ty
  return (ps, if resInt then .int else ext.ret)

def extClosureSignature (e : ExtFn) : Except Error (List Place.TL × Place.TL) := do
  let some (keys, rk) := e.keys | throw (.check s!"leaner: unbox: missing logical signature for external closure `{e.name}`")
  let (ps, ret) : List Ty × Ty := match e.kind with
    | .hpl _ ps r => (ps, r)
    | _ => (intSignature? e).getD (e.params.map (·.ty), e.ret)
  unless keys.length == ps.length do throw (.check s!"leaner: unbox: wrong logical arity for external closure `{e.name}`")
  return ((keys.zip ps).map fun (key, t) => Place.TL.stated key t, .stated rk ret)

def primInt (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) (ext : ExtFn) : M (Option Bound) := do
  let some (ps, r) := intSignature? ext | return none
  let xs' ← ((xs.zip ext.params).zip ps).zipIdx.mapM fun (((v, p), ty), j) =>
    if p.erased then renOp v else asTyOp v ty (.arg f j)
  some <$> bindE x t (if r == .int then .int else t) (.prim f xs')

def leanArg (f : Lean.Name) (i : Nat) (k : Option Ty.Lean) (v : Operand) (p : ExtParam) : M Operand := do
  let s := Boundary.Site.externParam p.ty p.erased p.poly
  asTyOp v (s.lay p.ty) (.arg f i) k

def leanCall (x : Var) (t : Ty) (head : List Operand → Expr) (own clo : Bool) (name : Lean.Name) (xs : List Operand) (sig : OpSig) (rpoly : Bool := false) : M Bound := do
  let keys ← callKeys x sig.name xs
  let xs' ← (xs.zip sig.params).zipIdx.mapM fun ((v, p), i) => leanArg sig.name i keys[i]? v p
  let r := (Boundary.Site.externResult rpoly).lay sig.ret
  let ok := if own then !clo || t.isObj else (r == .obj && t.leanObj) || Ty.sameRep r t
  if ok then bindE x t t (head xs') else bug s!"`{name}`, a {sig.ret.show}, bound as a {t.show}"

def primLean (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) (ext : ExtFn) : M Bound :=
  leanCall x t (.prim f) (ext.int || hplOwn f) false f xs ⟨ext.name, ext.params, ext.ret⟩ ext.rpoly

def opLean (x : Var) (t : Ty) (o : HplOp) (xs : List Operand) (sig : OpSig) : M Bound :=
  leanCall x t (.op o) true false sig.name xs sig

def cloLean (x : Var) (t : Ty) (o : CloOp) (xs : List Operand) : M Bound :=
  leanCall x t (.op (.clo o)) true (o matches .get _) o.sig.name xs o.sig

def primCalled (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) (ext : ExtFn) : M Bound := do
  match ext.copy with
  | some c => if (← read).sigs.contains c then letCall x t c xs else primLean x t f xs ext
  | none => primLean x t f xs ext

def primStd (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) (ext : ExtFn) : M Bound :=
  let args := (xs.zip ext.params).filter (!·.2.erased) |>.map (·.1)
  orBind (match ext.aop? with | some op => primNative x t f op args | none => pure none) <|
  orBind (primCopy x t f xs args) <|
  orBind (primMark x t f xs args ext) <|
  orBind (primSimd x t f xs ext) <|
  orBind (primInt x t f xs ext) <|
  primCalled x t f xs ext

def letLb (x : Var) (t : Ty) (o : LbOp) (xs : List Operand) : M Bound := do
  let lean := opLean x t (.lb o) xs o.sig
  match o, xs with
  | .link, [b, c, i] =>
    let c' ← renOp c
    match ← tyOf c'.var with
    | .adt n =>
      let (some (.ctor ci ..), some (.lit (.int _ li))) := ((← get).defs[c'.var]?, (← get).defs[← ren i.var]?)
        | bug "lb_link of an unknown cell"
      let some (Slot.Of.obj j) := ((← adtInfo n).ctors.find? (·.cidx == ci)).bind fun k => (k.placed.find? (·.lean == .obj li)).map (·.ours)
        | bug s!"lb_link: no object field {li} in {n}"
      let b' ← renOp b
      let jv ← emit .usizeTy .usize (.lit (.int .usize j))
      bindE x t t (.op (.lb .link) [b', c', .of jv])
    | _ => lean
  | .fin, [b, v] =>
    match (← get).hints[x]? with
    | some h@(.adt _) =>
      let b' ← renOp b
      let v' ← asTyOp v h (.arg o.sig.name 1) (← get).keys[x]?
      bindE x t h (.op (.lb .fin) [b', v'])
    | _ => lean
  | _, _ => catchall% lean

def letLate (x : Var) (t : Ty) (o : LateOp) (xs : List Operand) : M Bound := do
  match o with
  | .hole =>
    let ty := match (← get).hints[x]? with | some t@(.adt _) | some t@(.arr _) => t | _ => .obj
    bindE x t ty (.op (.late .hole) [])
  | .note =>
    match xs with
    | [c, i] =>
      let c' ← renOp c
      match ← tyOf c'.var with
      | .adt n =>
        let (some (.ctor ci ..), some (.lit (.int _ li))) := ((← get).defs[c'.var]?, (← get).defs[← ren i.var]?)
          | bug "late_note of an unknown cell"
        let some (Slot.Of.obj j) := ((← adtInfo n).ctors.find? (·.cidx == ci)).bind fun k => (k.placed.find? (·.lean == .obj li)).map (·.ours)
          | err s!"the late hole stored in field {li} of {n}, which is not an object field in hpl's layout (Hpl.Late)"
        let jv ← emit .usizeTy .usize (.lit (.int .usize j))
        bindE x t (.adt n) (.op (.late .note) [c', .of jv])
      | .obj =>
        let i' ← renOp i
        bindE x t .obj (.op (.late .note) [c', i'])
      | ct@.bool | ct@.u8 | ct@.u16 | ct@.u32 | ct@.u64 | ct@.usize | ct@.f64 | ct@.f32 | ct@.int | ct@(.struct ..) | ct@(.arr ..) | ct@(.sum ..) | ct@.u128 => err s!"the late hole stored in a {ct.show}, a by-value layout (Hpl.Late)"
    | _ => bug s!"late {repr o} with {xs.length} arguments"
  | .fill =>
    match xs with
    | [m, h, v] =>
      let m' ← renOp m
      let m' ← if (← tyOf m'.var) matches .struct .. | .sum _ | .arr _ then asTyOp m .obj (.arg o.sig.name 0) (← get).keys[m.var]? else pure m'
      let h' ← renOp h
      let tm ← tyOf m'.var
      match tm with
      | .obj | .adt _ =>
        let th ← tyOf h'.var
        let v' ← asTyOp v th (.arg o.sig.name 2) (← get).keys[h.var]?
        bindE x t tm (.op (.late .fill) [m', h', v'])
      | ct@.bool | ct@.u8 | ct@.u16 | ct@.u32 | ct@.u64 | ct@.usize | ct@.f64 | ct@.f32 | ct@.int | ct@(.struct ..) | ct@(.arr ..) | ct@(.sum ..) | ct@.u128 => err s!"the late cell filled is a {ct.show}, a by-value layout (Hpl.Late)"
    | _ => bug s!"late {repr o} with {xs.length} arguments"

def hplCall (x : Var) (t : Ty) (e : ExtFn) (ps : List Ty) (r : Ty) (xs : List Operand) (mk : List Operand → Expr) : M Bound := do
  let f := e.name
  if xs.length != ps.length then bug s!"`{f}` called with {xs.length} arguments for {ps.length} parameters"
  else
    let keys ← extKeys x f (some e) xs
    let xs' ← (xs.zip ps).zipIdx.mapM fun ((v, p), i) => asTyOp v p (.arg f i) keys[i]? (Boundary.extArgSite e i)
    bindE x t r (mk xs')

def letPrim (x : Var) (t : Ty) (f : Lean.Name) (xs : List Operand) : M Bound := do
  match (← read).exts[f]? with
  | none => bug s!"no entry for `{f}`"
  | some ext =>
    match ext.kind with
      | .hpl _ ps r => hplCall x t ext ps r xs (.prim f)
      | .cffi _ _ cargs cret _ =>
        let xs' ← cffiArgs f cargs (← callKeys x f xs) 0 0 (xs.zip ext.params)
        bindE x t (cret.layout cargs t) (.prim f xs')
      | .standard .. | .inline .. | .lean .. | .const .. | .static .. => primStd x t f xs ext

def letNatSmall (x : Var) (t : Ty) (c : Conv) (y : Operand) : M Bound := do
  let ty := c.held
  let y' ← renOp y
  let yt ← tyOf y'.var
  if ty == .usize && yt != .obj then
    if Ty.sameRep .usize t then bindE x t t (.lit (.int .usize 0)) else bug s!"natSmall usize bound as a {t.show}"
  else if !(ty matches .struct ..) && Ty.sameRep ty t then bindE x t t (.conv c y')
  else bug s!"natSmall {ty.show} bound as a {t.show}"

def letArith (x : Var) (t : Ty) (op : ArithOp) (y z : Operand) : M Bound := do
  let y' ← renOp y
  let z' ← renOp z
  let yt ← tyOf y'.var
  let zt ← tyOf z'.var
  let w : Ty := if yt == .int then .int else .usize
  if Ty.sameRep yt w && Ty.sameRep zt w && Ty.sameRep (if (op matches .lt | .le | .eq) then .bool else w) t then bindE x t t (.arith op y' z')
  else bug s!"arith on a {yt.show} and a {zt.show} bound as a {t.show}"

def letPap (x : Var) (t : Ty) (g : Lean.Name) (sym : String) (n : Nat) (ys : List Operand) : M Bound := do
  if !t.isObj then bug s!"a closure bound as a {t.show}"
  else
    let ctx ← read
    let keys ← callKeys x g ys n
    let boxed : M Bound := do
      let site := Boundary.Site.papArg false
      let ys' ← ys.zipIdx.mapM fun (v, i) => asTyOp v (site.lay .obj) (.capture g i) keys[i]? (some site)
      bindE x t t (.pap g sym n ys')
    match ctx.cloEntries[(g, ys.length)]? with
    | some (e, cps) =>
      let hs ← ys.mapM fun y => do tyOf (← ren y.var)
      if (ctx.refined.contains g || (hs.zip cps).all fun (h, c) => c == .obj || Ty.sameRep h c) && cps.all (·.isObj) then
        let ys' ← (ys.zip cps).zipIdx.mapM fun ((y, c), i) => asTyOp y ((Boundary.Site.cloLeanEntry true).lay c) (.capture g i) keys[i]? (some (.cloLeanEntry true))
        bindE x t t (.pap e sym n ys')
      else boxed
    | none => boxed

def letE (x : Var) (key : Ty.Lean) (t : Ty) : Expr → M Bound
  | .lit l => do if Layout.litOk (← read).adts t l then bindE x t t (.lit l) else bug s!"a literal bound as a {t.show}"
  | .reset .. | .reuse .. => bug "box reuse and reset/reuse are introduced after unboxing (Hpl.RC)"
  | .var y => do
    let v ← renOp y
    if y.cast == some .any && key == .anyTy && t == .obj then
      unless (← tyOf v.var) == .obj do err s!"opaque cast of x_{v.var} requires an object"
      bindE x t .obj (.var v)
    else
      let src ← keyOf v.var
      let refined := src.refineRead (some key)
      if t == .obj && (← tyOf v.var) == .obj && refined != src then
        let cx ← read
        let required := (cx.want refined).filter fun h => !Ty.sameBox cx.adts cx.shaped [] h
        if let some h := required.or (← get).hints[x]? then
          return ← aliasE x (← asTyOp y h .localValue refined)
      aliasE x v
  | .ctor cidx size us ss fs => letCtor x t cidx size us ss fs
  | .proj s y => letProj x t s y
  | .conv c y => do
    match c.kind key with
    | .rebox => bug "box reuse and reset/reuse are introduced after unboxing (Hpl.RC)"
    | .box => letBox x t c y
    | .unbox => letUnbox x t c y
    | .natSmall => letNatSmall x t c y
    | .retag | .reshape =>
      if c.src == .obj || c.dst == .obj then aliasE x (← renOp y)
      else aliasE x (← asTyOp y t .localValue (some key))
    | .natBox => do
      let y' ← renOp y
      let yt ← tyOf y'.var
      if Ty.sameRep yt .usize then bindE x t t (.conv c y') else bug s!"natBox of a {yt.show}"
  | .call f xs => letCall x t f xs
  | .prim f xs => letPrim x t f xs
  | .op (.late o) xs => letLate x t o xs
  | .op (.lb o) xs => letLb x t o xs
  | .op (.fuse o) xs => opLean x t (.fuse o) xs o.sig
  | .op (.drop o) xs => opLean x t (.drop o) xs o.sig
  | .op (.cat o) xs => opLean x t (.cat o) xs o.sig
  | .op (.excl o) xs => opLean x t (.excl o) xs o.sig
  | .op (.clo (.call s)) xs => hplCall x t (CloOp.call s).ext (.obj :: s.params) s.ret xs (.op (.clo (.call s)))
  | .op (.clo o) xs => cloLean x t o xs
  | .arith op y z => letArith x t op y z
  | .natCmp op y z sr => do
    if Ty.sameRep .bool t then bindE x t t (.natCmp op (← renOp y) (← renOp z) sr) else bug s!"a comparison bound as a {t.show}"
  | .pap g sym n ys => letPap x t g sym n ys
  | .ap f ys => do
    if !t.isObj then bug s!"an application bound as a {t.show}"
    else
      let params := (← get).keys[f.var]?.map (·.arguments)
      let f' ← asTyOp f (Boundary.Site.apArg.lay .obj) .applyFn
      let ys' ← ys.zipIdx.mapM fun (v, i) => asTyOp v (Boundary.Site.apArg.lay .obj) (.applyArg i) (params.bind (·[i]?))
      bindE x t t (.ap f' ys')
  | .op (.arr (.small m) el) [a] => do
    let a' ← renOp a
    let ta ← tyOf a'.var
    if ta.sameStorage (.arr el) && el.strided then bindE x t .bool (.op (.arr (.small m) el) [a'])
    else if el == .obj && ta == .obj then bindE x t .bool (.op (.arr (.small m) el) [a'])
    else bindE x t .bool (.lit (.bool false))
  | .wide op ys => do
    let ys' ← ys.mapM renOp
    if Layout.wideOk (← get).tys t op (ys'.map (·.var)) then bindE x t t (.wide op ys')
    else bug s!"a wide operation bound as a {t.show} or on operands of other layouts"
  | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ => bug "unboxed expression before the unboxing pass"

def jpParam (pt : Var × Place.TL) : M (Var × Place.TL) := do
  let t' ← newTy pt.1 pt.2.lay
  bindable pt.1 pt.2.lay t'
  setTy pt.1 t'
  pure (pt.1, pt.2.relay t')

def notePassed (x p : Var) : M Unit := do
  let x' ← ren x
  let e := (← get).defs[x']?
  if ← emptyArr x' then pure ()
  else
    let keys := (← get).keys
    let t ← match e.bind Expr.conv? with
      | some (c, _) => if c.kind (keys.getD x' .anyTy) == Conv.Kind.box then pure c.held else tyOf x'
      | none => tyOf x'
    modify fun s => { s with passed := s.passed.insert p (t :: s.passed.getD p []) }

def tryInternal (m : M α) : M (Option α) :=
  try some <$> m catch e => match e with
    | .cannot _ _ true => pure none
    | e => throw e

private def guardKey? (st : St) (a : Operand) : Option Ty.Lean := do
  let k ← st.keys[a.var]?
  let some v := st.ren[a.var]? | return k
  k.mergeEvidence? (← st.keys[v.var]?)

private def guardFits? (cx : Ctx) (st : St) (sources : HashMap Var Expr)
    (target : CloTarget) (captured : Nat) (c : Operand) : Option Unit := do
  if target matches .sig _ then return ()
  let actual ← guardKey? st c
  let (base, worker, arity) ← match target with
    | .decl g _ n => pure (g, g, n)
    | .entry e g _ n => do
      let (b, w, m) ← cx.guardEntry e captured
      guard (g == b && m == n)
      pure (b, w, m)
    | .flat f g entry => do
      guard (f == flatEntryName g captured)
      if entry then cx.guardEntry g captured else do
        let ((ps, _), vs) ← cx.keys g
        pure (g, g, ps.length + vs.length)
    | .sig _ => none
  let held ← match sources[(st.ren.getD c.var c).var]? with
    | some (.pap _ _ n ys) => do
      guard (n == arity)
      some <$> ys.mapM (guardKey? st)
    | some (.lit (.static (.clo _ _ n ys))) => do
      guard (n == arity && ys.length == captured)
      pure none
    | _ => catchall% pure none
  let check (name : Lean.Name) := do
    let ((ps, r), vs) ← cx.keys name
    let layouts ← cx.sigs[name]?
    ClosureGuard.residual? cx.datas id ps vs r layouts arity captured actual (held := held)
  let (slots, ts) ← check base
  if worker != base then
    let (workerSlots, us) ← check worker
    guard (ClosureGuard.aligned id slots ts == ClosureGuard.aligned id workerSlots us)

def guardAlts {α : Type} (guard : Bool) : List (Nat × α) → Option α → Option (α × α)
  | [(0, a0), (1, a1)], _ | [(1, a1), (0, a0)], _
  | [(0, a0)], some a1 | [(1, a1)], some a0 => if guard then some (a0, a1) else none
  | _, _ => none

def structArm {α : Type} : List (Nat × α) → Option α → Option α
  | (_, a) :: _, _ => some a
  | [], d => d

def codeAlts (x : Var) (track : Bool) : List (Nat × M Code) → M (List (Nat × Code))
  | [] => pure []
  | (tag, a) :: r => do
    (if track then modify fun s => { s with ctorOf := s.ctorOf.insert x tag } else pure () : M Unit)
    let a' ← a
    let r' ← codeAlts x track r
    pure ((tag, a') :: r')

def scopedAlts (x : Var) (lay : Ty) (alts : List (Nat × M Code)) : M (List (Nat × Code)) := do
  let outer := (← get).ctorOf
  let branches ← codeAlts x (lay matches .obj | .adt _ | .sum _) alts
  modify fun s => { s with ctorOf := outer }
  return branches

def codeOpt : Option (M Code) → M (Option Code)
  | none => pure none
  | some c => do
    let c' ← c
    pure (some c')

def jumpCtors (j : JoinId) (n : Nat) (known : Std.HashMap Var Nat) (c : Code) : List (Option Nat) :=
  let jumps : List (List (Option Nat)) := Code.walk (fun (kn : Std.HashMap Var Nat) _ fc => match fc with
    | .let x _ _ e k => k (match e with
      | .ctor tag .. => kn.insert x tag
      | .var y => match kn[y.var]? with
        | some t => kn.insert x t
        | none => kn
      | _ => catchall% kn)
    | .jp _ _ _ b k => b kn ++ k kn
    | .cases x alts d => alts.flatMap (fun (tag, a) => a (kn.insert x.var tag)) ++ (match d with | some c => c kn | none => [])
    | .jmp j' xs => if j' == j then [xs.map fun x => kn[x.var]?] else []
    | .inc _ _ k | .dec _ k => k kn
    | .ret _ | .unreachable => []) known c
  (List.range n).map fun i => match jumps.map fun xs => (xs[i]?).join with
    | some t :: rest => if rest.all (· == some t) then some t else none
    | _ => none

def code (c : Code) : M Code := Code.walk (ρ := HashMap Var Expr) (fun sources orig fc => match fc with
  | .let x t ct e k => do
    if ← deadProj e then
      let pre ← takePre
      pure (Code.wrapPlainArr pre .unreachable)
    else
      let (t', e) ← refineBinder x t e
      let main ← letE x t'.key t'.lay e
      let kx := ((← get).keys[x]?).getD t'.key
      if main.isSome && kx != t.key && t.lay == .obj && !(← get).hints.contains x then
        if let some h := (← read).want kx then modify fun s => { s with hints := s.hints.insert x h }
      let t := t'
      if main.isNone && ct then modify fun s => { s with ren := s.ren.modify x fun a => { a with cast := some t.ty } }
      let pre ← takePre
      (if main.isSome then adaptHint x else pure () : M Unit)
      let post ← takePre
      let sources := match e with
        | .op (.clo (.test ..)) [_] | .pap .. | .lit (.static (.clo ..)) => sources.insert x e
        | _ => catchall% sources
      let k' ← k sources
      pure (Code.wrapPlainArr (withSrc t.facts.src pre) (match main with | some (t', e') => .let x (t.relay t') ct e' (Code.wrapPlainArr (withSrc t.facts.src post) k') | none => Code.wrapPlainArr (withSrc t.facts.src post) k'))
  | .jp j ps jc body k => do
    let ps' ← ps.mapM jpParam
    let outer := (← get).ctorOf
    let known := ((ps.zip ps').zip (jumpCtors j ps.length outer orig)).foldl (fun m (((p, _), (p', _)), t) => match t with
      | some t => (m.insert p t).insert p' t
      | none => m) outer
    modify fun s => { s with ctorOf := known }
    let body' ← withReader (fun cx => { cx with jps := cx.jps.insert j ps' }) (body sources)
    modify fun s => { s with ctorOf := outer }
    let k' ← withReader (fun cx => { cx with jps := cx.jps.insert j ps' }) (k sources)
    pure (.jp j ps' jc body' k')
  | .jmp j xs => do
    match (← read).jps[j]? with
    | none => bug s!"unknown join point {j}"
    | some ps =>
      for (x, (p, _)) in xs.zip ps do notePassed x.var p
      if xs.length != ps.length then bug s!"a jump to {j} with {xs.length} arguments for {ps.length} parameters"
      else
        let keys ← argumentKeys s!"join {j}" xs (ps.map (·.2.key)) .erasedTy none
        let xs' ← (xs.zip ps).zipIdx.mapM fun ((x, (_, t)), i) => asTyOp x t.lay (.join j i) keys[i]?
        let pre ← takePre
        pure (Code.wrapPlainArr pre (.jmp j xs'))
  | .cases x alts dflt => do
    let x' ← renOp x
    let alts := alts.map fun (tag, a) => (tag, a sources)
    let dflt := dflt.map (· sources)
    match sources[x'.var]?, guardAlts true alts dflt with
    | some (.op (.clo (.test target captured)) [c]), some (a0, a1) =>
      let fits := (guardFits? (← read) (← get) sources target captured c).isSome
      let pre ← takePre
      let a0' ← a0
      let a1' ← if fits then tryInternal a1 else pure none
      pure (Code.wrapPlainArr pre (match a1' with | some a1' => .cases x' [(0, a0'), (1, a1')] none | none => a0'))
    | _, _ => catchall% do
      match ← tyOf x'.var with
      | .struct .. =>
        match structArm alts dflt with
        | some a =>
          let pre ← takePre
          let a' ← a
          pure (Code.wrapPlainArr pre a')
        | none =>
          let pre ← takePre
          pure (Code.wrapPlainArr pre .unreachable)
      | tx =>
        let pre ← takePre
        let alts' ← scopedAlts x'.var tx alts
        let d' ← codeOpt dflt
        pure (Code.wrapPlainArr pre (.cases x' alts' d'))
  | .ret x => do
    let x' ← asTyOp x (← read).ret .ret (← read).result
    let pre ← takePre
    pure (Code.wrapPlainArr pre (.ret x'))
  | .unreachable => pure .unreachable
  | .inc .. | .dec .. => bug "the unboxing pass runs before reference counting") {} c

attribute [irreducible] code

end Hpl.Unbox
