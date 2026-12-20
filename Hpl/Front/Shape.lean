module

public import Lean.Compiler.LCNF.Basic
import Gear.Fix
import Hpl.Front.LeanWf
import Hpl.Front.LcnfWalk
import Hpl.Front.Prim
import Lean.Compiler.LCNF.MonoTypes
import Lean.Compiler.LCNF.PhaseExt
public import Hpl.Front.Import.Ask

public section

open Lean Compiler.LCNF

namespace Hpl.Shape

def constFamily? (e : Expr) : Option Expr :=
  let rec peel : Expr → Nat → Option Expr
    | .lam _ _ b _, n => peel b (n + 1)
    | b, n => if n > 0 && !b.hasLooseBVars then some b else none
  peel e 0

def placeholder (i : Nat) : Expr := .fvar ⟨.num `_hpl_ph i⟩

def isPlaceholder : Expr → Bool
  | .fvar ⟨.num `_hpl_ph _⟩ => true
  | _ => false

def isParamField (e : Expr) : Bool := isPlaceholder e.consumeMData

open Hpl.Import in
partial def ofType (type : Expr) : LeanM Expr := do
  let type := type.headBeta
  if isPlaceholder type.getAppFn then return type.getAppFn
  match type with
  | .const .. => visitApp type #[]
  | .app .. => type.withApp visitApp
  | .forallE n d b bi =>
    let monoB ← ofType (b.instantiate1 anyExpr)
    match monoB with
    | .const ``lcErased _ => return erasedExpr
    | _ => return .forallE n (← ofType d) monoB bi
  | .sort _ => return erasedExpr
  | .mdata d b => return .mdata d (← ofType b)
  | .mvar _ => return type
  | _ => return anyExpr
where
  visitApp (f : Expr) (args : Array Expr) : LeanM Expr := do
    match f with
    | .const ``lcErased _ => return erasedExpr
    | .const ``lcAny _ => return anyExpr
    | .const declName us =>
      if let some info ← trivialOf? declName then
        let ctorType ← baseTypeOf info.ctorName []
        ofType (getParamTypes (← instForall ctorType args[*...info.numParams]))[info.fieldIdx]!
      else
        let mut result := mkConst declName
        let mut type ← baseTypeOf declName us
        if type.isErased then return erasedExpr
        for arg in args do
          let .forallE _ d b _ := type.headBeta | return anyExpr
          let arg := arg.headBeta
          if isPlaceholder arg.getAppFn then
            result := mkApp result arg.getAppFn
          else if d matches .const ``lcErased _ | .sort _ then
            result := mkApp result (← ofType arg)
          else if let some t := constFamily? arg then
            result := mkApp result (← ofType t)
          else
            result := mkApp result anyExpr
          type := b.instantiate1 arg
        return result
    | _ => return anyExpr

open Hpl.Import in
def fieldTemplate (ctor : Name) : LeanM (Option (Name × Nat × Array Expr)) := do
  let some (.ctorInfo cv) ← constOf? ctor | return none
  let mut t ← baseTypeOf ctor []
  for i in [0:cv.numParams] do
    let .forallE _ _ b _ := t.headBeta | return none
    t := b.instantiate1 (placeholder i)
  return some (cv.induct, cv.numParams, ← (getParamTypes t).mapM ofType)

open Hpl.Import in
def fieldShapes (s : Expr) (ctor : Name) : LeanM (Option (Array Expr)) := do
  let some (.ctorInfo cv) ← constOf? ctor | return none
  let args := s.getAppArgs
  unless s.getAppFn.constName? == some cv.induct && args.size == cv.numParams do return none
  let some (_, _, fs) ← fieldTemplate ctor | return none
  return some (fs.map fun f => f.replace fun e =>
    match e with
    | .fvar ⟨.num `_hpl_ph i⟩ => args[i]?
    | _ => none)

open Hpl.Import in
def baseDecl? (n : Name) : LeanM (Option (Decl .pure)) := do
  if let some d ← baseOf? n then return some d
  if let some p := Prim.redArgOf? n then return ← baseOf? p
  return none

structure Template where
  vars : Nat
  params : Array Expr
  result : Expr

abbrev Templates := Std.HashMap Name Template

structure St where
  templates : Templates := {}
  next : Nat := 0
  bind : Std.HashMap Nat Expr := {}
  poison : Std.HashSet Nat := {}
  resolved : ExprStructMap (Expr × Nat) := {}
  unified : Std.HashSet (Expr × Expr) := {}
  checked : Std.HashSet (Expr × Expr) := {}
  edges : Array (Expr × Expr) := #[]
  vars : Std.HashMap FVarId Expr := {}
  sigs : Std.HashMap Name (Array Expr × Expr) := {}
  imports : Std.HashMap Name (Array Expr × Expr) := {}
  jps : Std.HashMap FVarId (Array Expr) := {}
  byDecl : Std.HashMap Name (Std.HashMap FVarId Expr) := {}
  schemes : Std.HashMap FVarId (Expr × Std.HashSet Nat) := {}
  order : Array FVarId := #[]
  uses : Std.HashMap FVarId (Array Expr) := {}
  polys : Std.HashMap Name (Array (FVarId × Expr × Array Expr)) := {}

abbrev M := StateRefT St CoreM

def mvarNum? : Expr → Option Nat
  | .mvar ⟨.num .anonymous n⟩ => some n
  | _ => none

def fresh : M Expr := modifyGet fun s => (.mvar ⟨.num .anonymous s.next⟩, { s with next := s.next + 1 })

def freshen (t : Expr) : M Expr := do
  match t with
  | .const ``lcAny _ => fresh
  | .app f a => return .app (← freshen f) (← freshen a)
  | .forallE n d b bi => return .forallE n (← freshen d) (← freshen b) bi
  | .mdata d b => return .mdata d (← freshen b)
  | _ => return t

def edge (a b : Expr) : M Unit := modify fun s => { s with edges := s.edges.push (a, b) }

partial def deref (e : Expr) (root : Option Nat := none) : M (Expr × Option Nat) := do
  match mvarNum? e with
  | some n =>
    if (← get).poison.contains n then return (anyExpr, some n)
    match (← get).bind[n]? with
    | some v => deref v (some n)
    | none => return (e, some n)
  | none => return (e, root)

partial def occurs (n : Nat) (e : Expr) : StateT ExprSet M Bool := do
  if !e.hasExprMVar then return false
  let (e, _) ← deref e
  if e.isMVar then return mvarNum? e == some n
  if !e.hasExprMVar || (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .app f a => return (← occurs n f) || (← occurs n a)
  | .forallE _ d b _ => return (← occurs n d) || (← occurs n b)
  | .mdata _ b => occurs n b
  | _ => return false

private def assign (n : Nat) (v : Expr) : M Unit :=
  modify fun s => { s with bind := s.bind.insert n v, resolved := {}, unified := {}, checked := {} }

partial def unify (a b : Expr) : M Unit := do
  let (a, _) ← deref a.consumeMData
  let (b, _) ← deref b.consumeMData
  if a == b || (!a.hasExprMVar && !b.hasExprMVar) then return
  match mvarNum? a, mvarNum? b with
  | some m, some n => if m != n then assign m b
  | some m, none => unless ← (occurs m b).run' {} do assign m b
  | none, some n => unless ← (occurs n a).run' {} do assign n a
  | none, none =>
    if (← get).unified.contains (a, b) then return
    if a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
      for (x, y) in a.getAppArgs.zip b.getAppArgs do unify x y
    match a, b with
    | .forallE _ d b' _, .forallE _ e c _ => unify d e; unify b' c
    | _, _ => pure ()
    modify fun s => { s with unified := s.unified.insert (a, b) }

partial def zonk (e : Expr) : M Expr := do
  let (e, _) ← deref e
  match e with
  | .app f a => return .app (← zonk f) (← zonk a)
  | .forallE n d b bi => return .forallE n (← zonk d) (← zonk b) bi
  | .mdata d b => return .mdata d (← zonk b)
  | _ => return e

def mvarsIn (e : Expr) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match mvarNum? e, e with
  | some n, _ => acc.insert n
  | none, .app f a => mvarsIn a (mvarsIn f acc)
  | none, .forallE _ d b _ => mvarsIn b (mvarsIn d acc)
  | none, .mdata _ b => mvarsIn b acc
  | none, _ => acc

def instantiate (t : Expr) (fixed : Std.HashSet Nat) : M Expr :=
  let rec go : Expr → StateT (Std.HashMap Nat Expr) M Expr
    | .app f a => return .app (← go f) (← go a)
    | .forallE n d b bi => return .forallE n (← go d) (← go b) bi
    | .mdata d b => return .mdata d (← go b)
    | e => match mvarNum? e with
      | some n => do
        if fixed.contains n then return e
        if let some v := (← get)[n]? then return v
        let v ← fresh
        modify (·.insert n v)
        return v
      | none => return e
  (go t).run' {}

def shapeOf (fv : FVarId) : M Expr := do
  let some (t, fixed) := (← get).schemes[fv]? | return (← get).vars.getD fv anyExpr
  let i ← instantiate t fixed
  modify fun s => { s with uses := s.uses.insert fv ((s.uses.getD fv #[]).push i) }
  return i

def setShape (fv : FVarId) (e : Expr) : M Unit := modify fun s => { s with vars := s.vars.insert fv e }

def erasedValue (t : Expr) : Bool := t.isConstOf ``PUnit

def argShape : Arg .pure → M Expr
  | .fvar fv => do
    let t ← shapeOf fv
    if erasedValue t then fresh else pure t
  | _ => return erasedExpr

def argAt (args : Array (Arg .pure)) (i : Nat) : M Expr := argShape (args[i]?.getD .erased)

def arrayPrim : String → Option (Option Nat × List Nat × Option Char)
  | "lean_array_get_size" | "lean_array_size" => some (some 1, [], none)
  | "lean_array_fget" | "lean_array_uget" => some (some 1, [], some 'e')
  | "lean_array_get" => some (some 2, [1], some 'e')
  | "lean_array_fset" | "lean_array_set" | "lean_array_uset" => some (some 1, [3], some 'a')
  | "lean_array_push" => some (some 1, [2], some 'a')
  | "lean_array_pop" | "lean_array_fswap" | "lean_array_swap" => some (some 1, [], some 'a')
  | "lean_mk_array" => some (none, [2], some 'a')
  | "lean_mk_empty_array_with_capacity" => some (none, [], some 'a')
  | _ => none

def markTarget? (env : Environment) (fn : String) : Option Nat := do
  let row ← Prim.linRows.find? (·.op == .propagateMark .arr)
  guard (getExternNameFor env `c row.name == some fn)
  row.arg? .arr2

def arrOf (e : Expr) : Expr := mkApp (mkConst ``Array) e

def fieldsVia (s : Expr) (ctor : Name) : M (Array Expr) := do
  let some (.ctorInfo cv) := (← getEnv).find? ctor | return #[]
  let mut t := mkConst cv.induct
  for _ in [0:cv.numParams] do t := mkApp t (← fresh)
  edge s t
  return (← fieldShapes t ctor).getD #[]

private def Template.localResult (sig : Template) (r : Expr) : Expr :=
  go sig.result r
where
  go : Expr → Expr → Expr
    | .fvar x, r => if r.isMVar && !sig.params.any (·.containsFVar x) then anyExpr else r
    | .app f a, .app g b => .app (go f g) (go a b)
    | .forallE _ d b _, .forallE n a c bi => .forallE n (go d a) (go b c) bi
    | .mdata _ t, .mdata m u => .mdata m (go t u)
    | _, r => r

def Template.apply (sig : Template) (args : Array (Arg .pure)) (result : Expr)
    (fixed : Option (Array Expr × Expr)) : M Expr := do
  let vars ← (Array.range sig.vars).mapM fun _ => fresh
  let specialize (e : Expr) := freshen (e.replace fun
    | .fvar ⟨.num `_hpl_ph i⟩ => vars[i]?
    | _ => none)
  for a in args, p in sig.params, i in [:args.size] do
    let actual ← argShape a
    if p.hasFVar then edge actual (← specialize p)
    if let some t := fixed.bind (·.1[i]?) then edge actual (← freshen t)
  let x ← freshen result
  edge (← specialize sig.result) x
  if let some (_, r) := fixed then edge (← freshen r) x
  return x

def letShape (decl : LetDecl .pure) : M Expr := do
  let env ← getEnv
  match decl.value with
  | .lit _ | .erased => pure decl.type
  | .proj typeName i y => do
    let x ← freshen decl.type
    if let some (.inductInfo { ctors := [c], .. }) := env.find? typeName then
      if (← hasTrivialStructure? typeName).isNone then
        if let some f := (← fieldsVia (← shapeOf y) c)[i]? then edge f x
    pure x
  | .const f _ args => do
    if let some (.ctorInfo cv) := env.find? f then
      let x ← freshen decl.type
      if (← hasTrivialStructure? cv.induct).isNone then
        let fs ← fieldsVia x f
        for (a, ft) in (args.extract cv.numParams).zip fs do edge (← argShape a) ft
      pure x
    else if let some (ps, r) := (← get).sigs[f]? then
      if ps.size == args.size then
        if let some sig := (← get).templates[f]? then
          if sig.params.size == args.size then return ← sig.apply args decl.type (some (ps, sig.localResult r))
        for (a, p) in args.zip ps do edge (← argShape a) p
        let x ← freshen decl.type
        edge r x
        pure x
      else
        if ps.size < args.size then
          for (a, p) in args.zip ps do edge (← argShape a) p
        pure decl.type
    else
      let fixed := (← get).imports[f]?.filter (·.1.size == args.size)
      if let some sig := (← get).templates[f]? then
        if sig.params.size == args.size then return ← sig.apply args decl.type fixed
      if let some (ps, r) := fixed then
        for (a, p) in args.zip ps do edge (← argShape a) (← freshen p)
        let x ← freshen decl.type
        edge r x
        return x
      match getExternAttrData? env f |>.bind (getExternEntryFor · `c) with
      | some (.standard _ fn) =>
        if let some (arr?, vals, res) := arrayPrim fn then
          let x ← freshen decl.type
          let el ← fresh
          if let some i := arr? then edge (← argAt args i) (arrOf el)
          for i in vals do edge (← argAt args i) el
          match res with
          | some 'e' => edge el x
          | some _ => edge (arrOf el) x
          | none => pure ()
          pure x
        else if let some i := markTarget? env fn then
          let x ← freshen decl.type
          edge (← argAt args i) x
          pure x
        else pure decl.type
      | _ => pure decl.type
  | .fvar f args => do
    if args.isEmpty then
      let x ← freshen decl.type
      edge (← shapeOf f) x
      pure x
    else
      let mut s ← shapeOf f
      let mut ok := true
      for _ in args do
        match s.consumeMData with
        | .forallE _ _ b _ => s := b
        | _ => ok := false
      if ok then
        let x ← freshen decl.type
        edge s x
        pure x
      else pure decl.type

def code (ret : Expr) (c : Code .pure) (shared : Std.HashMap FVarId Expr) : M Unit :=
  Lcnf.walk (ρ := Unit) (γ := M Unit) (fun _ _ fc => match fc with
    | .let decl k => do
      let lo := (← get).next
      let e0 := (← get).edges.size
      let x ← letShape decl
      let st ← get
      if st.next > lo then
        let es := st.edges.extract e0 st.edges.size
        for (a, b) in es do unify a b
        let t ← zonk x
        let mut fixed := {}
        for (a, b) in es do
          for n in mvarsIn b (mvarsIn a {}) do
            if n < lo then fixed := mvarsIn (← zonk (.mvar ⟨.num .anonymous n⟩)) fixed
        modify fun s => { s with bind := st.bind, resolved := st.resolved, unified := st.unified, checked := st.checked }
        if (mvarsIn t {}).toList.any (!fixed.contains ·) then
          modify fun s => { s with schemes := s.schemes.insert decl.fvarId (t, fixed), order := s.order.push decl.fvarId }
      setShape decl.fvarId (shared.getD decl.fvarId x)
      k ()
    | .jp jd b k => do
      let ps := jd.params
      let mut pss := #[]
      for p in ps do
        let s ← freshen p.type
        setShape p.fvarId s
        pss := pss.push s
      modify fun st => { st with jps := st.jps.insert jd.fvarId pss }
      b ()
      k ()
    | .jmp fv args => do
      let ps := (← get).jps.getD fv #[]
      for (a, p) in args.zip ps do edge (← argShape a) p
    | .cases c alts => do
      let env ← getEnv
      let d ← shapeOf c.discr
      let triv ← hasTrivialStructure? c.typeName
      for (alt, k) in alts do
        match alt with
        | .alt ctor ps _ =>
          let fs ← if triv.isSome || !(env.find? ctor matches some (.ctorInfo _)) then pure #[] else fieldsVia d ctor
          for h : i in [0:ps.size] do
            let s ← freshen ps[i].type
            setShape ps[i].fvarId s
            if let some info := triv then
              if i == info.fieldIdx then edge d s
            else if let some f := fs[i]? then edge f s
          k ()
        | .default _ => k ()
    | .ret fv => do edge (← shapeOf fv) ret
    | .unreach _ | .fun .. => pure ()) () c

private def resolveShape (e : Expr) (left : Nat) : M (Expr × Nat) := do
  if !e.hasExprMVar then return (e, 0)
  if let some r := (← get).resolved[ExprStructEq.mk e]? then return r
  let r ← match e with
    | .app f a => do
      let (f, i) ← resolveShape f left
      let (a, j) ← resolveShape a left
      pure (mkApp f a, max i j + 1)
    | .mdata d b => do
      let (b, i) ← resolveShape b left
      pure (mkMData d b, i + 1)
    | .forallE n d b bi => do
      let (d, i) ← resolveShape d left
      let (b, j) ← resolveShape b left
      pure (mkForall n bi d b, max i j + 1)
    | _ => do
      let some n := mvarNum? e | return (e, 1)
      if (← get).poison.contains n then return (anyExpr, 1)
      let some v := (← get).bind[n]? | return (anyExpr, 1)
      let fuel + 1 := left | throwError "leaner: cyclic shape assignment"
      let (u, i) ← resolveShape v fuel
      pure (u, i + 1)
  modify fun s => { s with resolved := s.resolved.insert e r }
  return r
termination_by (left, sizeOf e)

def resolve (e : Expr) : M Expr := do
  return (← resolveShape e (← get).bind.size).1

partial def chain (e : Expr) : M (List Nat × Expr) := do
  match mvarNum? e with
  | some n =>
    if (← get).poison.contains n then return ([n], anyExpr)
    match (← get).bind[n]? with
    | some v => let (ns, w) ← chain v; return (n :: ns, w)
    | none => return ([n], anyExpr)
  | none => return ([], e)

private def matchesShape (symmetric : Bool) (p a : Expr) : Bool :=
  let a := a.consumeMData
  match _hp : p.consumeMData with
  | p => p == a || p.isConstOf ``lcAny || (symmetric && a.isConstOf ``lcAny) || (p.isApp && a.isApp && instArgs p a) || instPi p a
termination_by 2 * sizeOf p + 1
where
  instArgs : Expr → Expr → Bool
    | .app f x, .app g y => instArgs f g && matchesShape symmetric x y
    | f, g => f == g
  termination_by f _ => 2 * sizeOf f
  instPi : Expr → Expr → Bool
    | .forallE _ d b _, .forallE _ d' b' _ => matchesShape symmetric d d' && matchesShape symmetric b b'
    | _, _ => false
  termination_by f _ => 2 * sizeOf f

private def checkAt (a b : Expr) (left : Nat) : M Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b || (!a.hasExprMVar && !b.hasExprMVar) then return false
  let fuel + 1 := left | throwError "leaner: cyclic shape comparison"
  if (← get).checked.contains (a, b) then return false
  let (ca, a') ← chain a
  let (cb, b') ← chain b
  let u ← resolve a'
  let v ← resolve b'
  if u == v then return false
  let mut compound := false
  if a'.isApp && b'.isApp && a'.getAppFn == b'.getAppFn && a'.getAppNumArgs == b'.getAppNumArgs then
    let mut changed := false
    for (x, y) in a'.getAppArgs.zip b'.getAppArgs do
      if ← checkAt x y fuel then changed := true
    if changed then return true
    compound := true
  if let (.forallE _ d b _, .forallE _ e c _) := (a', b') then
    let x ← checkAt d e fuel
    let y ← checkAt b c fuel
    if x || y then return true
    compound := true
  let bad := (← get).poison
  let live := (ca ++ cb).filter (!bad.contains ·)
  if !live.isEmpty && !(compound && matchesShape true u v) then
    modify fun s => { s with poison := live.foldl (·.insert ·) s.poison, resolved := {}, checked := {} }
    return true
  modify fun s => { s with checked := s.checked.insert (a, b) }
  return false
termination_by left

def check (a b : Expr) : M Bool := do
  if a == b || (!a.hasExprMVar && !b.hasExprMVar) then return false
  let left := (← get).bind.size
  let (u, i) ← resolveShape a left
  let (v, j) ← resolveShape b left
  if u == v then return false
  checkAt a b (max i j)

def rootParams (d : Decl .pure) : Import.LeanM (Array Expr) := do
  let base ← baseDecl? d.name
  d.params.mapM fun p => do
    if let some b := base then
      if let some bp := b.params.find? (·.binderName == p.binderName) then
        if (b.params.filter (·.binderName == p.binderName)).size == 1 then
          return ← ofType bp.type
    return p.type

def resultType : Nat → Expr → Expr
  | n + 1, .forallE _ _ b _ => resultType n b
  | _, t => t

def instOf (p a : Expr) : Bool := matchesShape false p a

def infer (decls : Array (Decl .pure)) (roots : Array Name) (imports : Std.HashMap Name (Array Expr × Expr) := {})
    (fixed : Std.HashMap Name (Array (Option Expr)) := {}) (shared : Std.HashMap Name (Std.HashMap FVarId Expr) := {})
    (templates : Templates := {}) :
    CoreM (Std.HashMap Name (Std.HashMap FVarId Expr) × Std.HashMap Name Expr) := do
  let go : M (Std.HashMap Name (Std.HashMap FVarId Expr) × Std.HashMap Name Expr) := do
    for d in decls do
      let ps ← if let some ps := fixed[d.name]? then
          (d.params.zip ps).mapM fun (p, s?) => match s? with | some s => pure s | none => freshen p.type
        else if roots.contains d.name then
          (← rootParams d).mapM pure
        else d.params.mapM (freshen ·.type)
      let r ← freshen (resultType d.params.size d.type)
      modify fun s => { s with sigs := s.sigs.insert d.name (ps, r) }
    for d in decls do
      let .code c := d.value | continue
      let (ps, r) := (← get).sigs[d.name]!
      modify fun s => { s with vars := {}, jps := {}, schemes := {}, order := #[], uses := {} }
      for (p, s) in d.params.zip ps do setShape p.fvarId s
      code r c (shared.getD d.name {})
      modify fun s => { s with byDecl := s.byDecl.insert d.name s.vars,
                               polys := s.polys.insert d.name (s.order.map fun x => (x, s.schemes[x]!.1, s.uses.getD x #[])) }
    for (a, b) in (← get).edges do unify a b
    modify fun s => { s with unified := {} }
    let bound := (← get).next + 1
    let _ ← Gear.Fix.shrinkM (fun poisoned => bound - poisoned) (fun _ => do
      for (a, b) in (← get).edges do
        let _ ← check a b
      return (← get).poison.size) (← get).poison.size
    let mut out := {}
    let names := ((← get).byDecl.toArray.map (·.1)).qsort (·.cmp · == .lt)
    for n in names do
      let vs := ((← get).byDecl[n]?).getD {}
      let mut own : Std.HashMap FVarId Expr := {}
      for (fv, t, is) in ((← get).polys.getD n #[]).reverse do
        let rs ← is.mapM resolve
        if let some i := is[0]? then
          if rs.all (· == rs[0]!) then unify t i
        own := own.insert fv t
      let mut m := {}
      for (fv, s) in vs do
        let r ← resolve (own.getD fv s)
        if r != anyExpr then m := m.insert fv r
      out := out.insert n m
    let mut rets := {}
    for (n, (_, r)) in (← get).sigs do
      let r ← resolve r
      if r != anyExpr then rets := rets.insert n r
    return (out, rets)
  go.run' { imports, templates }

end Hpl.Shape
