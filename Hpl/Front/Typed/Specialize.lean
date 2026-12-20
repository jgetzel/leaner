module

public import Hpl.Front.Typed.Transport
import Hpl.Front.Typed.ArrayTraversal
import Hpl.Front.LcnfWalk
import Lean.Util.CollectFVars

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

namespace Specialize

private abbrev BaseCode := Compiler.LCNF.Decl .pure
private abbrev Originals := Std.HashMap Name BaseCode

private inductive Mode where
  | types
  | values

private structure Key where
  decl : Name
  levels : List Level
  types : Array (Nat × Lean.Expr)
  kinds : Array Lean.Expr
  deriving BEq, Hashable

private def Key.name (key : Key) : Name :=
  .num (key.decl ++ `_hpl_specialize) (hash key).toNat

private structure Request where
  key : Key
  captures : Array Lean.Expr

private structure Domain where
  levels : Std.HashSet Level := {}
  types : Std.HashSet Lean.Expr := {}
  kinds : Std.HashSet (Array Lean.Expr) := {}

private def Domain.add (d : Domain) (k : Key) : Domain :=
  { levels := k.levels.foldl (·.insert ·) d.levels
    types := k.types.foldl (fun s (_, t) => s.insert t) d.types
    kinds := d.kinds.insert k.kinds }

private def Domain.contains (d : Domain) (k : Key) : Bool :=
  k.levels.all d.levels.contains && (k.kinds.isEmpty || d.kinds.contains k.kinds) && k.types.all fun (_, t) => d.types.contains t

private def argument? (t : Lean.Expr) : Option Lean.Expr := do
  guard (!t.hasMVar && !t.hasLevelParam && !t.hasLooseBVars)
  let t ← (normalize t).toOption
  return t.replace fun
    | .const n us => some (.const n (us.map Level.normalize))
    | .sort u => some (.sort u.normalize)
    | _ => none

private def close (decl : Name) (levels : List Level) (types : Array (Nat × Lean.Expr))
    (scope : Array Binder) : Option Request := do
  let mut free := types.foldl (fun s (_, t) => collectFVars s t) {}
  let mut params := #[]
  if !free.fvarIds.isEmpty then
    for b in scope.reverse do
      unless free.fvarSet.contains b.fvarId do continue
      let kind ← argument? b.view.logical
      params := params.push (b.fvarId, kind)
      free := collectFVars free kind
  guard (params.size == free.fvarIds.size)
  let mut captures := #[]
  let mut kinds := #[]
  for (id, kind) in params.reverse do
    kinds := kinds.push (kind.abstract captures)
    captures := captures.push (mkFVar id)
  let types := types.map fun (i, t) => (i, t.abstract captures)
  return ⟨⟨decl, levels.map Level.normalize, types, kinds⟩, captures⟩

private def sharedLayout? (ev : Nested.Evidence) (formal : Lean.Expr) (v : View) : Option Bool := do
  guard (formal != v.storage && !formal.consumeMData.isAny && v.role == .value &&
    Transport.specializes formal v.storage)
  let (.ok _, memo) := Hpl.Layout.layoutOf ev.cx ev.memo formal | none
  let (.ok _, memo) := Hpl.Layout.layoutOf ev.cx memo v.storage | none
  let ev := { ev with memo }
  let a ← Nested.knownLayout? ev.cx ev.memo formal
  let b ← Nested.knownLayout? ev.cx ev.memo v.storage
  return ev.shared formal v.storage a b false

private def invariant (d : BaseCode) (i : Nat) (x : FVarId) : Bool := Id.run do
  let .code body := d.value | return false
  return !Lcnf.any (fun node => Id.run do
    let .let l _ := node | return false
    let .const n _ args := l.value | return false
    if n != d.name then return false
    let some (.fvar y) := args[i]? | return true
    return x != y) body

private def invariantView? (ev : Nested.Evidence) (stored : Provenance.StoredValues) (op : Operand) : Option View := do
  let .fvar x := op.arg | none
  let source := op.castFrom?.getD op.expected
  if let some (v, t) := stored.get? x then
    if t == source.storage && (t == op.formal || t == v.storage) && Provenance.forgets source.logical v.logical &&
        sharedLayout? ev op.formal v == some true then return v
  let v ← op.castFrom?
  guard (sharedLayout? ev op.formal v).isSome
  return v

private def invariantType? (ev : Nested.Evidence) (stored : Provenance.StoredValues) (types : TypeFacts)
    (d : BaseCode) (i : Nat) (b : Binder) (op : Operand) : Option Lean.Expr := do
  let v ← invariantView? ev stored op
  guard (b.role == .value && op.role == .value && op.formal == b.view.storage &&
    op.expected == b.view && !b.view.logical.hasFVar && !b.view.logical.hasLevelParam &&
    !v.logical.hasFVar && Provenance.forgets b.view.logical v.logical)
  let t ← argument? ((annotation? `borrowed v.logical).getD v.logical)
  guard ((types.storage t).toOption == some v.storage && invariant d i b.fvarId)
  return if (annotation? `borrowed b.view.logical).isSome then b.view.logical.updateMData! t else t

private def request? (mode : Mode) (ev : Nested.Evidence) (p : Program) (originals : Originals)
    (stored : Provenance.StoredValues) (scope : Array Binder) (n : Name) (app : Application) : Option Request := do
  let sig ← p.signatures[n]?
  guard (p.bodies.contains n && sig.inlineAttr? != some .noinline && app.args.size == sig.params.size)
  let .known levels := app.levels | none
  guard (!levels.any fun u => u.hasParam || u.hasMVar)
  let mut types := #[]
  match mode with
  | .types =>
    let result ← app.entryResult?
    guard (sharedLayout? ev result.formal result.instantiated == some false ||
      app.args.any fun op => op.role == .value && sharedLayout? ev op.formal op.expected == some false)
    for op in app.args, b in sig.params, i in [:app.args.size] do
      if b.role != .type then continue
      guard (op.role == .type)
      let .type t := op.arg | continue
      let some t := argument? t | continue
      if t.isFVar then continue
      types := types.push (i, t)
  | .values =>
    guard (!stored.isEmpty || app.args.any (·.castFrom?.isSome))
    let d ← originals[n]?
    for op in app.args, b in sig.params, i in [:app.args.size] do
      let some t := invariantType? ev stored p.input.types d i b op | continue
      types := types.push (i, t)
  guard (!types.isEmpty)
  if let some req := close n levels types scope then return req
  let closed := types.filter fun (_, t) => !t.hasFVar
  guard (!closed.isEmpty)
  close n levels closed #[]

private abbrev Requests := Array (FVarId × Request)

private def bind (scope : Array Binder) (ps : Array Binder) : Array Binder :=
  ps.foldl (fun s b => if b.role == .type then s.push b else s) scope

private def collect (request : Array Binder → Name → Application → Option Request)
    (scope : Array Binder) (acc : Requests) (body : Body) : Requests := Id.run do
  match body with
  | .let b v next =>
    let key? := match v with
      | .const n app none none => request scope n app
      | _ => none
    let scope := if b.role == .type then scope.push b else scope
    return collect request scope (key?.map (fun k => acc.push (b.fvarId, k)) |>.getD acc) next
  | .fun _ sig _ inner next | .jp _ sig inner next =>
    return collect request scope (collect request (bind scope sig.params) acc inner) next
  | .cases _ _ _ alts _ =>
    let mut acc := acc
    for ⟨(arm, inner), _h⟩ in alts.attach do
      acc := collect request (arm.map (fun a => bind scope a.params) |>.getD scope) acc inner
    return acc
  | .jmp .. | .ret .. | .unreach .. => return acc
termination_by sizeOf body
decreasing_by
  all_goals first | decreasing_trivial | (have := Array.sizeOf_lt_of_mem _h; simp at *; omega)

private abbrev Subst := FVarIdMap Lean.Expr

private def replace (s : Subst) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .fvar x => s.get? x
    | _ => none

private def specializeCode (s : Subst) (code : Compiler.LCNF.Code .pure) : Compiler.LCNF.Code .pure :=
  let params (ps : Array (Param .pure)) := ps.map fun p => { p with type := replace s p.type }
  let args (as : Array (Arg .pure)) := as.map fun a => match a with
    | .type t => .type (replace s t)
    | .fvar x => (s.get? x).map (Arg.type ·) |>.getD a
    | .erased => .erased
  let value (v : LetValue .pure) := match v with
    | .const n us as => LetValue.const n us (args as)
    | .fvar f as => .fvar f (args as)
    | .erased | .lit .. | .proj .. => v
  Lcnf.rewrite (fun _ node => match node with
    | .let d k => .let { d with type := replace s d.type, value := value d.value } k
    | .fun d b k => .fun ⟨d.fvarId, d.binderName, params d.params, replace s d.type, b⟩ k
    | .jp d b k => .jp ⟨d.fvarId, d.binderName, params d.params, replace s d.type, b⟩ k
    | .jmp x as => .jmp x (args as)
    | .cases c alts =>
      let alts := alts.map fun (alt, k) => match alt with
        | .alt n ps _ => Alt.alt n (params ps) k
        | .default _ => .default k
      .cases ⟨c.typeName, replace s c.resultType, c.discr, alts⟩
    | .ret x => .return x
    | .unreach t => .unreach (replace s t)) code

private def instantiate (mode : Mode) (d : BaseCode) (key : Key) (casts : Array SlotCast) :
    Except String (BaseCode × Array SlotCast) := do
  let .code body := d.value | throw s!"cannot specialize external `{d.name}`"
  let mut s : Subst := {}
  let mut values : Subst := {}
  let mut domains := #[]
  let mut captures : Array (Param .pure) := #[]
  let mut vars := #[]
  for kind in key.kinds do
    let id : FVarId := ⟨.num `_hpl_type_capture captures.size⟩
    captures := captures.push ⟨id, id.name, kind.instantiateRev vars, false⟩
    domains := domains.push (id.name, kind, BinderInfo.default)
    vars := vars.push (mkFVar id)
  for (i, t) in key.types do
    let t := t.instantiateRev vars
    let some b := d.params[i]? | throw s!"missing parameter {i} of `{d.name}`"
    match mode with
    | .types => s := s.insert b.fvarId t
    | .values => values := values.insert b.fvarId t
  let params := (d.instantiateParamsLevelParams key.levels).map fun b =>
    { b with type := (values.get? b.fvarId).getD (replace s b.type) }
  let mut type ← normalize (d.instantiateTypeLevelParams key.levels)
  for b in params do
    let .forallE name dom rest bi := type.consumeMData | throw s!"missing domain of `{d.name}`"
    let dom := (values.get? b.fvarId).getD dom
    domains := domains.push (name, dom.abstract vars, bi)
    vars := vars.push b.toExpr
    type := rest.instantiate1 ((s.get? b.fvarId).getD b.toExpr)
  type := domains.foldr (fun (n, d, bi) t => Lean.Expr.forallE n d t bi) (type.abstract vars)
  let code := body.instantiateValueLevelParams d.levelParams key.levels
  let code := if s.isEmpty then code else specializeCode s code
  let casts := casts.map fun c =>
    { c with target := replace s (c.target.instantiateLevelParamsNoCache d.levelParams key.levels) }
  return ({ d with name := key.name, levelParams := [], params := captures ++ params, type, value := .code code }, casts)

private def redirect (mode : Mode) (src : BaseCode) (requests : Requests) : Except String BaseCode := do
  let .code code := src.value | throw s!"cannot redirect calls in external `{src.name}`"
  let calls := requests.foldl (fun m (x, k) => m.insert x k) ({} : FVarIdMap Request)
  let code ← Lcnf.mapLetsM (fun d next => do
    let some ⟨k, captures⟩ := calls.get? d.fvarId | return .let d next
    let .const n us args := d.value | throw s!"expected call to `{k.decl}`"
    unless n == k.decl && us.map Level.normalize == k.levels do throw s!"unexpected specialization of `{n}`"
    for (i, t) in k.types do
      match mode, args[i]? with
      | .types, some (.type a) => unless argument? a == some (t.instantiateRev captures) do throw s!"unexpected type argument {i} at `{n}`"
      | .values, some (.fvar _) => pure ()
      | _, _ => throw s!"unexpected argument {i} at `{n}`"
    return .let { d with value := .const k.name [] (captures.map Arg.type ++ args) } next) code
  return { src with value := .code code }

private inductive Change where
  | ready (decl : BaseCode) (sig : Signature) (body : Body)
  | redirected (decl : BaseCode)

private def workersFor? (mode : Mode) (p : Program) (ev : Nested.Evidence) (originals : Originals) :
    Except String (Option (Program × Originals)) := do
  let input := p.input
  let request := request? mode ev p originals
  let values : Std.HashMap Name Provenance.StoredValues := match mode with
    | .types => {}
    | .values => Provenance.storedValues p
  let mut schemes := p.schemes
  let mut changes : Array Change := #[]
  let mut domain : Domain := {}
  let mut todo := []
  for (n, d) in originals do
    let some body := p.bodies[n]? | continue
    let some sig := p.signatures[n]? | throw s!"missing signature of `{n}`"
    let requests := collect (request (values.getD n {})) (bind #[] sig.params) #[] body
    for (_, ⟨k, _⟩) in requests do
      domain := domain.add k
      todo := k :: todo
    unless requests.isEmpty do changes := changes.push (.redirected (← redirect mode d requests))
  if todo.isEmpty then return none
  let rank : Std.HashMap Name Nat := input.base.sccs.zipIdx.foldl (init := {}) fun ranks (group, i) =>
    group.foldl (·.insert · i) ranks
  let rankOf := fun n => rank.getD (p.specializations.getD n n) 0
  let mut workers : Std.HashMap Name Key := {}
  let mut slotCasts := p.slotCasts
  while let k :: rest := todo do
    todo := rest
    let name := k.name
    if let some prior := workers[name]? then
      unless prior == k do throw s!"specialization key collision at `{name}`"
      continue
    if schemes.contains name || input.abi.contains name || p.signatures.contains name || input.types.heads.contains name then
      throw s!"specialization name collision at `{name}`"
    workers := workers.insert name k
    let some src := originals[k.decl]? | throw s!"missing declaration `{k.decl}`"
    let (copy, casts) ← instantiate mode src k (p.slotCasts.getD k.decl #[])
    unless casts.isEmpty do slotCasts := slotCasts.insert name casts
    schemes := schemes.insert name (Scheme.ofDecl copy)
    let (sig, some body) ← (prepareDecl input.types schemes copy).mapError (fun e => s!"`{name}`: {e}")
      | throw s!"missing body `{name}`"
    let recursive := domain.add k
    let parent := rankOf k.decl
    let mut stored := values.getD k.decl {}
    if let .values := mode then
      for (i, _) in k.types do
        let some b := sig.params[i]? | throw s!"missing parameter {i} of `{name}`"
        stored := stored.insert b.fvarId (b.view, b.view.storage)
    let requests := (collect (request stored) (bind #[] sig.params) #[] body).filter fun (_, ⟨child, _⟩) =>
      let callee := rankOf child.decl
      callee < parent || (callee == parent && recursive.contains child)
    if requests.isEmpty then
      changes := changes.push (.ready copy sig body)
    else
      for (_, ⟨child, _⟩) in requests do todo := child :: todo
      changes := changes.push (.redirected (← redirect mode copy requests))
  let mut signatures := p.signatures
  let mut bodies := p.bodies
  let mut updated := originals
  for change in changes do
    let (d, sig, body) ← match change with
      | .ready d sig body => pure (d, sig, body)
      | .redirected d => do
        let (sig, some body) ← (prepareDecl input.types schemes d).mapError (fun e => s!"`{d.name}`: {e}")
          | throw s!"missing specialized body `{d.name}`"
        pure (d, sig, body)
    updated := updated.insert d.name d
    signatures := signatures.insert d.name sig
    bodies := bodies.insert d.name body
  let specializations := workers.fold (fun m n k => m.insert n (p.specializations.getD k.decl k.decl)) p.specializations
  return some ({ p with slotCasts, signatures, bodies, specializations }, updated)

private def run? (prepared : Prepared) (ev : Nested.Evidence) : Except String (Option Program) := do
  let p := prepared.program
  let originals := prepared.templates
  let mut changed ← ArrayTraversal.runWithDecls? p originals
  for mode in [Mode.types, .values] do
    let (q, decls) := changed.getD (p, originals)
    if let some next ← workersFor? mode q ev decls then changed := some next
  return changed.map Prod.fst

end Specialize

def Prepared.specialize? (p : Prepared) (ev : Nested.Evidence) : Except String (Option Program) :=
  Specialize.run? p ev

end Hpl.Typed
