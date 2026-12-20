module

public import Hpl.Front.Typed.Provenance
import Gear.Graph
import Hpl.Front.LcnfWalk
import Hpl.Front.PrimSym
import Lean.Compiler.LCNF.AlphaEqv
import Lean.Compiler.LCNF.InferType
import Lean.Util.CollectFVars
import Lean.Util.CollectLevelParams

public section

namespace Hpl.Typed.ArrayTraversal

open Lean Compiler.LCNF

private abbrev BaseDeclCode := Compiler.LCNF.Decl .pure
private abbrev BaseBody := Compiler.LCNF.Code .pure
private abbrev Args := Array (Arg .pure)

private structure Key where
  loop : Name
  input : Lean.Expr
  deriving BEq, Hashable

private def Key.name (k : Key) : Name :=
  .num (k.loop ++ `_hpl_traverse) (hash k.input).toNat

private structure Request where
  key : Key
  source : Lean.Expr
  result : Lean.Expr
  payload : Lean.Expr

private structure Separate where
  size : Name
  empty : Name
  push : Name

private structure Plan where
  key : Key
  traversal : Provenance.Traversal
  separate : Option Separate
  buffer : FVarId
  index : FVarId
  output : FVarId
  outputIndex : Nat
  writes : FVarIdHashSet

private def Plan.result (p : Plan) := p.traversal.result.logical

private def Plan.payload (p : Plan) := p.traversal.payload.logical

private def Plan.destination (p : Plan) := if p.separate.isSome then p.output else p.buffer

private def arrayOp? (ops : Provenance.Primitives) (n : Name) : Option AOp := do
  let row ← ops[n]?
  let .arr .arr op := row.op | none
  guard (row.layout n == row.roles)
  return op

def helpers : List Name := Prim.namesOf [.arr .arr .size, .arr .arr .mkEmpty, .arr .arr .push]

private def separate? (ops : Provenance.Primitives) : Option Separate := do
  let get := fun op => Prim.externRows.findSome? fun row =>
    if row.op == .arr .arr op && arrayOp? ops row.name == some op then some row.name else none
  return ⟨← get .size, ← get .mkEmpty, ← get .push⟩

private def arg? (args : Args) (i : Nat) : Option FVarId := do
  let .fvar x ← args[i]? | none
  return x

private def closed (t : Lean.Expr) := !t.hasFVar && !t.hasLevelParam

private def parameters (d : BaseDeclCode) : Array (Param .pure) :=
  let vars := d.params.map (·.toExpr)
  d.params.mapIdx fun i p =>
    if p.type.hasLooseBVars then { p with type := p.type.instantiateRev (vars.take i) } else p

private def rebind? (source : Lean.Expr) (params : Array (Param .pure)) (values : Array Lean.Expr)
    (levels : List Name) (us : List Level) (instantiate : Lean.Expr → Lean.Expr) : Option Lean.Expr := do
  if closed source then return source
  let args := (params.zip values).filter (fun (b, _) => (kindLevel? b.type).isSome)
  let vars := (collectFVars {} source).fvarIds.map mkFVar
  let binders ← vars.mapM fun x => do
    let #[(b, _)] := args.filter (·.2 == x) | none
    return b
  let names := (collectLevelParams {} source).params.toList
  let universes ← names.mapM fun n => do
    let [(u, _)] := (levels.zip us).filter (fun (_, v) => v.isEquiv (mkLevelParam n)) | none
    return mkLevelParam u
  let replacements := binders.map (·.toExpr)
  let rebind := fun (e : Lean.Expr) =>
    (e.instantiateLevelParamsNoCache names universes).replaceFVars vars replacements
  guard (binders.all fun b => eqvTypes (rebind (instantiate b.type)) b.type)
  let input := rebind source
  guard (eqvTypes (instantiate input) source)
  return input

private def readTypes (ops : Provenance.Primitives) (buffer index : FVarId) (body : Body) : List Lean.Expr :=
  let rec collect (reads : FVarIdHashSet) (types : List Lean.Expr) (body : Body) : List Lean.Expr := Id.run do
    let uses := fun (app : Application) => app.args.foldl (fun acc op => match op.arg with
      | .fvar x => if op.role == .value && reads.contains x then op.expected.logical :: acc else acc
      | _ => acc) types
    match body with
    | .let b v next =>
      let types := match v with
        | .const _ app .. | .fvar _ app | .quot _ app => uses app
        | .requireCast x _ target => if reads.contains x then target.logical :: types else types
        | _ => types
      let read : Bool := match v with
        | .alias x | .requireCast x .. => reads.contains x
        | .const n app none none =>
          app.args.size == 4 && app.args[1]?.any (·.arg == .fvar buffer) &&
            app.args[2]?.any (·.arg == .fvar index) && (arrayOp? ops n matches some .uget | some .ugetBor)
        | _ => false
      return collect (if read then reads.insert b.fvarId else reads) types next
    | .fun _ _ _ inner next | .jp _ _ inner next =>
      return collect reads (collect reads types inner) next
    | .cases _ _ _ alts _ =>
      let mut acc := types
      for ⟨(_, inner), _h⟩ in alts.attach do
        acc := collect reads acc inner
      return acc
    | .jmp _ app => return uses app
    | .ret .. | .unreach .. => return types
  termination_by sizeOf body
  decreasing_by
    all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)
  collect {} [] body

private structure Bounds where
  zero : FVarIdHashSet := {}
  lengths : FVarIdMap (FVarId × Lean.Expr) := {}

private structure Site where
  caller : Name
  id : FVarId
  levels : List Level
  args : Args
  expected : Lean.Expr
  bounds : Bounds

private def Site.request? (s : Site) (d : BaseDeclCode) (t : Provenance.Traversal)
    (reads : List Lean.Expr) : Option Request := do
  let args := s.args
  let us := s.levels
  guard (s.bounds.zero.contains (← arg? args t.index))
  let (a, source) ← s.bounds.lengths.get? (← arg? args t.limit)
  guard (arg? args t.array == some a)
  guard (args.size <= d.params.size && us.length == d.levelParams.length &&
    source.isAppOfArity ``Array 1 && !Primitive.isOpaqueMajor source.appArg!.consumeMData)
  let supplied := d.params.take args.size
  guard (!t.result.logical.hasAnyFVar fun x => !supplied.any (·.fvarId == x))
  let vars := supplied.map (·.toExpr)
  let values := args.map (·.toExpr)
  let instantiate := fun (e : Lean.Expr) =>
    (e.instantiateLevelParamsNoCache d.levelParams us).replaceFVars vars values
  let result ← (normalize (instantiate t.result.logical)).toOption
  let expected ← (normalize s.expected).toOption
  guard (expected.getForallArity == d.params.size - args.size &&
    Provenance.traversalResult expected.getForallBody result)
  let result := Provenance.withResult result expected
  let input ← do
    let params := (parameters d).take t.array
    let candidates : Array Lean.Expr := params.zipIdx.filterMap fun (b, i) => do
      let a ← match b.type.consumeMData with
        | .sort (.succ u) => pure (mkApp (mkConst ``Array [u]) b.toExpr)
        | a => do
          guard (a.isAppOfArity ``Array 1 && args[i]? == args[t.array]?)
          pure a
      guard (eqvTypes (instantiate a) source)
      return a
    let candidates := candidates.toList.eraseDups
    if let [a] := candidates then pure a
    else if let [a] := candidates.filter (fun a => reads.all (Provenance.forgets · a.appArg!)) then pure a
    else rebind? source params values d.levelParams us instantiate
  return ⟨⟨d.name, input⟩, source, result, instantiate t.payload.logical⟩

private def plan? (separate : Option Separate)
    (key : Key) (t : Provenance.Traversal) (d : BaseDeclCode) : Option Plan := do
  let .code body := d.value | none
  let separate ← if key.input == t.payload.logical then pure none else some <$> separate
  let array ← d.params[t.array]?
  guard (d.inlineAttr? != some .noinline && (Provenance.forgets array.type key.input ||
    (array.type.isAppOfArity ``Array 1 && Primitive.isOpaqueMajor array.type.appArg!)))
  let buffer := array.fvarId
  let index := (← d.params[t.index]?).fvarId
  let output : FVarId := ⟨buffer.name ++ `_hpl_output⟩
  let mut outputIndex := t.array + 1
  for b in d.params, i in [:d.params.size] do
    if t.payload.logical.containsFVar b.fvarId then outputIndex := max outputIndex (i + 1)
  let writes ← Lcnf.foldM (fun writes node => do
    let .let l _ := node | return writes
    let .const n us args := l.value | return writes
    if n != d.name then return writes
    guard (List.isEqv us (d.levelParams.map mkLevelParam) Level.isEquiv && args.size == d.params.size)
    for b in d.params, arg in args do
      if (kindLevel? b.type).isSome then guard (arg.toExpr == b.toExpr)
    return writes.insert (← arg? args t.array)) ({} : FVarIdHashSet) body
  guard (!writes.isEmpty)
  return { key, traversal := t, separate, buffer, index, output, outputIndex, writes }

private structure Loop where
  inBounds : Bool := false
  fills : FVarIdHashSet := {}
  written : FVarIdHashSet := {}

private def Loop.contains (s : Loop) (p : Plan) (x : FVarId) : Bool :=
  x == p.buffer || s.fills.contains x || s.written.contains x || p.traversal.continuations.contains x

private def Loop.uses (s : Loop) (p : Plan) (a : Arg .pure) : Bool :=
  match a with
  | .fvar x => s.contains p x
  | .type .. | .erased => false

private def rewrite (ops : Provenance.Primitives) (p : Plan) (body : BaseBody) : Option BaseBody :=
  Lcnf.walk (ρ := Loop) (γ := Option BaseBody) (fun s node fc => do
    match fc with
    | .let l next =>
      match l.value with
      | .const n us args =>
        if let some pack := p.traversal.packs.get? l.fvarId then
          guard (Provenance.forgets l.type pack.result)
          let params := pack.result.getAppArgs
          let args ← args.mapIdxM fun i a => do
            if let some t := params[i]? then
              let .type old := a | none
              guard (Provenance.forgets old t)
              return Arg.type t
            if pack.positions.contains i then
              guard (a == .fvar p.buffer)
              return .fvar p.destination
            guard (!s.uses p a)
            return a
          let .let _ k := node | none
          match k with
          | .return x => guard (x == l.fvarId && pack.result == p.result)
          | .let parent _ => guard (p.traversal.packs.contains parent.fvarId)
          | _ => none
          return .let { l with type := pack.result, value := .const n us args } (← next s)
        if n == p.key.loop then
          let .let _ (.return x) := node | none
          guard (s.inBounds && x == l.fvarId && Provenance.traversalResult l.type p.result)
          let a := p.traversal.array
          let y ← arg? args a
          guard (s.written.contains y && !(args.set! a .erased).any (s.uses p))
          let args := if p.separate.isSome then
            (args.set! a (.fvar p.buffer)).insertIdx! p.outputIndex (.fvar y)
          else args
          return .let { l with type := p.result, value := .const p.key.name us args } (.return x)
        match arrayOp? ops n, args with
        | some .uget, _ | some .ugetBor, _ =>
          if let #[_, .fvar a, .fvar i, .erased] := args.take 4 then
            if a == p.buffer && i == p.index then
              let e := p.key.input.appArg!
              let tail := args.extract 4
              guard (s.inBounds && !tail.any (s.uses p))
              guard (if tail.isEmpty then Provenance.forgets l.type e else e.consumeMData.isForall)
              let type := if tail.isEmpty then e else l.type
              let value := LetValue.const n p.key.input.getAppFn.constLevels! (args.set! 0 (.type e))
              return .let { l with type, value } (← next s)
        | some .uset, #[_, .fvar a, .fvar i, .fvar v, .erased] =>
          if (a == p.buffer || s.fills.contains a) && i == p.index then
            guard (s.inBounds && !s.contains p v)
            unless p.writes.contains l.fvarId do
              return ← next { s with fills := s.fills.insert l.fvarId }
            let type := p.payload
            let e := Arg.type (pu := .pure) type.appArg!
            let us := type.getAppFn.constLevels!
            let value := match p.separate with
              | some out => LetValue.const out.push us #[e, .fvar p.output, .fvar v]
              | none => .const n us #[e, .fvar p.buffer, .fvar i, .fvar v, .erased]
            return .let { l with type, value } (← next { s with written := s.written.insert l.fvarId })
        | _, _ => pure ()
        guard (!args.any (s.uses p))
      | .fvar x args =>
        guard (!s.contains p x)
        if let some call := p.traversal.calls.get? l.fvarId then
          let .let _ (.return y) := node | none
          guard (y == l.fvarId && Provenance.traversalResult l.type p.result)
          let args ← args.mapIdxM fun i a => do
            if i == call.typeIndex then return Arg.type p.payload
            if call.positions.contains i then
              let .fvar id := a | none
              if s.inBounds then
                guard (p.traversal.continuations.contains id)
                return a
              guard (id == p.buffer)
              return .fvar p.destination
            guard (!s.uses p a)
            return a
          return .let { l with type := p.result, value := .fvar x args } (.return y)
        guard (!args.any (s.uses p))
      | .proj _ _ x => guard (!s.contains p x)
      | .lit _ | .erased => pure ()
      return .let l (← next s)
    | .cases c alts =>
      guard (!s.contains p c.discr)
      let alts ← alts.mapM fun (alt, k) => do
        let guarded := c.typeName == ``Bool && p.traversal.tests.contains c.discr &&
          (alt matches .alt ``Bool.true _ _)
        return Lcnf.Alt.withCode alt (← k { s with inBounds := s.inBounds || guarded })
      return .cases ⟨c.typeName, p.result, c.discr, alts⟩
    | .jp d b k =>
      return .jp ⟨d.fvarId, d.binderName, d.params, Provenance.withResult p.result d.type, ← b s⟩ (← k s)
    | .jmp _ args =>
      guard (!args.any (s.uses p))
      return node
    | .ret x =>
      if let some pack := p.traversal.packs.get? x then
        guard (pack.result == p.result)
        return node
      guard (x == p.buffer && p.traversal.packs.isEmpty)
      return .return p.destination
    | .unreach _ => return .unreach p.result
    | .fun d b k =>
      if p.traversal.continuations.contains d.fvarId then
        guard s.inBounds
        return .fun ⟨d.fvarId, d.binderName, d.params, Provenance.withResult p.result d.type, ← b s⟩ (← k s)
      guard (!d.collectUsed.any (s.contains p))
      return .fun d (← k s)) {} body

private def worker? (ops : Provenance.Primitives) (p : Plan) (d : BaseDeclCode) : Option BaseDeclCode := do
  let .code body := d.value | none
  let mut params := (parameters d).map fun b => if b.fvarId == p.buffer then { b with type := p.key.input } else b
  if p.separate.isSome then
    params := params.insertIdx! p.outputIndex { fvarId := p.output, binderName := `out, type := p.payload, borrow := false }
  let type := params.foldr (fun b t => mkForall b.binderName .default b.type (t.abstract #[b.toExpr])) p.result
  guard (!type.hasFVar && !type.hasLooseBVars)
  return { d with name := p.key.name, params, type, value := .code (← rewrite ops p body) }

private structure Calls where
  bounds : Bounds := {}
  sites : Std.HashMap Name (List Site) := {}

private def Calls.groups (calls : Calls) : Array (List Name) :=
  let dependencies := calls.sites.fold (fun graph n sites => sites.foldl (fun graph s =>
    if calls.sites.contains s.caller then graph.insert s.caller (n :: graph.getD s.caller []) else graph)
    (graph.insertIfNew n [])) ({} : Gear.Graph Name)
  dependencies.sccs []

private def Bounds.used (bounds : Bounds) (args : Args) : Bool :=
  args.any (fun a => match a with
    | .fvar x => bounds.zero.contains x
    | _ => false) && args.any (fun a => match a with
    | .fvar x => (bounds.lengths.get? x).any fun (y, _) => args.contains (.fvar y)
    | _ => false)

private def collect (ops : Provenance.Primitives) (candidates : NameSet) (caller : Name)
    (code : BaseBody) (s : Calls) : Calls :=
  Lcnf.fold (fun s node => Id.run do
    let .let l _ := node | return s
    let bounds := s.bounds
    match l.value with
    | .lit (.usize 0) => return { s with bounds := { bounds with zero := bounds.zero.insert l.fvarId } }
    | .const n us args =>
      if candidates.contains n && bounds.used args then
        let site := { caller, id := l.fvarId, levels := us, args, expected := l.type, bounds : Site }
        return { s with sites := s.sites.insert n (site :: s.sites.getD n []) }
      if let #[e, .fvar a] := args then
        if e != .erased && arrayOp? ops n == some .usize then
          let lengths := bounds.lengths.insert l.fvarId (a, mkApp (mkConst ``Array us) e.toExpr)
          return { s with bounds := { bounds with lengths } }
      return s
    | _ => return s) { s with bounds := {} } code

private abbrev Redirects := FVarIdMap (Plan × Request)

private def redirect (calls : Redirects) (body : BaseBody) : Option BaseBody :=
  Lcnf.mapLetsM (fun d next => do
    let some (p, req) := calls.get? d.fvarId | return .let d next
    let .const n us args := d.value | none
    guard (n == p.key.loop)
    let call := fun args => Compiler.LCNF.Code.let { d with type := req.result, value := .const p.key.name us args } next
    let some out := p.separate | return call args
    guard (p.outputIndex <= args.size)
    let size : FVarId := ⟨d.fvarId.name ++ `_hpl_size⟩
    let dst : FVarId := ⟨d.fvarId.name ++ `_hpl_output⟩
    let src := req.source
    let input ← arg? args p.traversal.array
    return .let { fvarId := size, binderName := `size, type := mkConst ``Nat,
                  value := .const out.size src.getAppFn.constLevels! #[.type src.appArg!, .fvar input] } <|
      .let { fvarId := dst, binderName := `out, type := req.payload,
             value := .const out.empty req.payload.getAppFn.constLevels! #[.type req.payload.appArg!, .fvar size] }
        (call (args.insertIdx! p.outputIndex (.fvar dst)))) body

private def paramOrder (d : BaseDeclCode) (body : BaseBody) : Array Nat :=
  let indices := d.params.zipIdx.foldl (fun m (b, i) => m.insert b.fvarId i) ({} : FVarIdMap Nat)
  let add := fun (order : Array Nat) i => if order.contains i then order else order.push i
  let used := Lcnf.fold (fun order node => Id.run do
    let .let l _ := node | return order
    let .const _ _ args := l.value | return order
    return args.foldl (fun order arg => match arg with
      | .fvar x => (indices.get? x).map (add order) |>.getD order
      | .type .. | .erased => order) order) #[] body
  (Array.range d.params.size).foldl add used

private def tailCalls (entry : Name) (body : BaseBody) : NameSet :=
  Lcnf.walk (ρ := NameSet) (γ := NameSet) (fun targets node fc =>
    match fc with
    | .let l k => Id.run do
      let .let _ (.return x) := node | return k targets
      let .const n [] _ := l.value | return targets
      if x != l.fvarId || n == entry then return targets
      return targets.insert n
    | .fun _ _ k => k targets
    | .jp _ b k => k (b targets)
    | .cases _ alts => alts.foldl (fun acc (_, k) => k acc) targets
    | .jmp .. | .ret _ | .unreach _ => targets) {} body

private def unpeelEntry? (p : Program) (decls : Std.HashMap Name BaseDeclCode) (entry : BaseDeclCode)
    (sig : Signature) : Option BaseDeclCode := do
  let .code body := entry.value | none
  guard (entry.inlineAttr? != some .noinline && !sig.result.logical.hasFVar)
  let [name] := (tailCalls entry.name body).toList | none
  let loop ← decls[name]?
  let .code code := loop.value | none
  guard (loop.inlineAttr? != some .noinline && loop.levelParams.isEmpty &&
    loop.params.size == entry.params.size && (← p.signatures[name]?).result == sig.result)
  let left := paramOrder entry body
  let right := paramOrder loop code
  let mut ids : FVarIdMap FVarId := {}
  let mut order := Array.replicate left.size 0
  for i in left, j in right do
    let a ← entry.params[i]?
    let b ← loop.params[j]?
    guard (!a.type.hasFVar && a.type == b.type && a.borrow == b.borrow)
    ids := ids.insert b.fvarId a.fvarId
    order := order.set! i j
  guard (Id.run ((AlphaEqv.eqv body code).run ids))
  let code ← Lcnf.mapLetsM (fun d next => do
    let .const n us args := d.value | return .let d next
    if n != name then return .let d next
    guard (us.isEmpty && args.size == order.size)
    let args ← order.mapM (args[·]?)
    return .let { d with value := .const entry.name [] args } next) body
  return { entry with recursive := true, value := .code code }

private def forwardedExit? (types : TypeFacts) (x y : FVarId) : BaseBody → Option BaseBody
  | .return z => do
    guard (z == x)
    return .return y
  | .let d k => do
    let .const n us args := d.value | none
    guard (types.ctors.contains n && args.contains (.fvar x))
    let args := args.map fun a => if a == .fvar x then .fvar y else a
    let tail ← forwardedExit? types d.fvarId d.fvarId k
    return .let { d with value := .const n us args } tail
  | _ => none

private def explicitExits? (types : TypeFacts) (sig : Signature) (d : BaseDeclCode) : Option BaseDeclCode := do
  guard (d.recursive && d.inlineAttr? != some .noinline)
  let .code body := d.value | none
  let result := sig.result.logical.consumeMData
  let (code, changed) := (Lcnf.walk (ρ := Unit) (γ := StateM Bool BaseBody) (fun _ _ fc => do
    if let .fun f _ k := fc then return .fun f (← k ())
    let node := (← (fc.map (· ())).seq).embed
    let .let l (.cases c) := node | return node
    let .const n us := l.type.getAppFn | return node
    unless c.discr == l.fvarId && c.typeName == n && c.resultType == result &&
        Provenance.containsOpaqueArray l.type do return node
    let some head := types.heads[n]? | return node
    unless head.implementation.isNone && head.trivial.isNone && head.impureTrivial.isNone do return node
    let args := l.type.getAppArgs
    let alts ← c.alts.mapM fun alt => do
      let .alt ctor ps k := alt | return alt
      let id : FVarId := ⟨c.discr.name ++ `_hpl_exit ++ ctor⟩
      let some exit := forwardedExit? types c.discr id k | return alt
      let some info := types.ctors[ctor]? | return alt
      unless info.info.numParams == args.size && info.info.numFields == ps.size &&
          (getParamTypes info.type |>.take args.size).all (fun t => t.isSort) do return alt
      let .ok cell := types.cell ctor l.type | return alt
      let fields := cell.fields.map (·.view.logical)
      unless !fields.any Provenance.containsOpaqueArray && fields.isEqv (ps.map (·.type)) eqvTypes do return alt
      let value := LetValue.const ctor us (args.map Arg.type ++ ps.map (fun p => .fvar p.fvarId))
      set true
      return Lcnf.Alt.withCode alt (.let { fvarId := id, binderName := `exit, type := l.type, value } exit)
    return .let l (.cases ⟨n, result, c.discr, alts⟩)) () body).run false
  guard changed
  return { d with value := .code code }

private def discover? (p : Program) (ops : Provenance.Primitives) (schemes : Std.HashMap Name Scheme)
    (d : BaseDeclCode) (calls : Redirects) : Option (BaseDeclCode × Provenance.Traversal × List Lean.Expr) := do
  let sig ← p.signatures[d.name]?
  let prepare := fun (source : BaseDeclCode) => do
    let .code code := source.value | none
    let code ← if calls.isEmpty then some code else redirect calls code
    let (_, some body) ← (prepareDecl p.input.types schemes { source with value := .code code }).toOption | none
    return (source, body)
  let (source, body) ← ((explicitExits? p.input.types sig d).bind prepare) <|>
    (if calls.isEmpty then (d, ·) <$> p.bodies[d.name]? else prepare d)
  let t ← Provenance.traversal? p ops sig body
  let buffer := (← sig.params[t.array]?).fvarId
  let index := (← sig.params[t.index]?).fvarId
  return (source, t, readTypes ops buffer index body)

private def unpeel? (p : Program) (decls : Std.HashMap Name BaseDeclCode) (schemes : Std.HashMap Name Scheme) :
    Except String (Option (Program × Std.HashMap Name BaseDeclCode)) := do
  let mut changed := none
  for (n, sig) in p.signatures do
    unless Provenance.traversalCandidate sig do continue
    let some d := decls[n]?.bind (unpeelEntry? p decls · sig) | continue
    let (sig, some body) ← (prepareDecl p.input.types schemes d).mapError (fun e => s!"`{n}`: {e}")
      | throw s!"missing traversal body `{n}`"
    let (q, updated) := changed.getD (p, decls)
    let q := { q with signatures := q.signatures.insert n sig, bodies := q.bodies.insert n body }
    changed := some (q, updated.insert n d)
  return changed

def runWithDecls? (p : Program) (decls : Std.HashMap Name (Compiler.LCNF.Decl .pure)) :
    Except String (Option (Program × Std.HashMap Name (Compiler.LCNF.Decl .pure))) := do
  let mut schemes := p.schemes
  let unpeeled ← unpeel? p decls schemes
  let (p, decls) := unpeeled.getD (p, decls)
  let ops := Provenance.primitives p.input
  let candidates := p.signatures.fold (fun names n sig =>
    if Provenance.traversalCandidate sig then names.insert n else names) ({} : NameSet)
  let calls := decls.fold (fun calls name d => match d.value with
    | .code code => collect ops candidates name code calls
    | .extern _ => calls) ({} : Calls)
  let separate := separate? ops
  let mut roots := p.specializations
  let mut changes := #[]
  let mut redirects : Std.HashMap Name Redirects := {}
  for group in calls.groups do
    let nested := redirects
    for n in group do
      let some d := decls[n]? | continue
      let some (loop, t, reads) := discover? p ops schemes d (nested.getD n {}) | continue
      let mut plans : Std.HashMap Key (Option Plan) := {}
      for site in calls.sites.getD n [] do
        let some req := site.request? loop t reads | continue
        let key := req.key
        if !plans.contains key then
          let plan := do
            let plan ← plan? separate key t loop
            return (plan, ← worker? ops plan loop)
          plans := plans.insert key (plan.map Prod.fst)
          if let some (_, worker) := plan then
            if schemes.contains worker.name || p.input.abi.contains worker.name || p.input.types.heads.contains worker.name then
              throw s!"array worker name collision at {worker.name}"
            schemes := schemes.insert worker.name (Scheme.ofDecl worker)
            roots := roots.insert worker.name (p.specializations.getD n n)
            changes := changes.push (n, worker)
        if let some (some plan) := plans[key]? then
          let prior := redirects.getD site.caller {}
          redirects := redirects.insert site.caller (prior.insert site.id (plan, req))
  for (name, _) in redirects do
    let some d := decls[name]? | throw s!"missing traversal caller {name}"
    changes := changes.push (name, d)
  if changes.isEmpty then return unpeeled
  let mut signatures := p.signatures
  let mut bodies := p.bodies
  let mut updated := decls
  for (origin, d) in changes do
    let d ← match redirects[origin]? with
      | none => pure d
      | some calls => do
        let .code code := d.value | throw s!"missing body for {d.name}"
        let some code := redirect calls code | throw s!"invalid array traversal call in {d.name}"
        pure { d with value := .code code }
    let (sig, some body) ← (prepareDecl p.input.types schemes d).mapError (fun e => s!"`{d.name}`: {e}")
      | throw s!"missing array traversal body `{d.name}`"
    updated := updated.insert d.name d
    signatures := signatures.insert d.name sig
    bodies := bodies.insert d.name body
  return some ({ p with signatures, bodies, specializations := roots }, updated)

end Hpl.Typed.ArrayTraversal
