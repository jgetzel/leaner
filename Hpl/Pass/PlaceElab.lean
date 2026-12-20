module

public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
public import Hpl.Pass.PlaceCheck
import Hpl.Pass.PlaceSub
import Gear.Graph
import Hpl.Pass.Place
open Gear

public section

set_option autoImplicit false

namespace Hpl.Place
open Std

namespace Solve

private def isMeta (n : String) : Bool := n.startsWith "?"

private def metaOf : LTy → Option String
  | .data n [] => if isMeta n then some n else none
  | .data _ (_ :: _) | .scalar | .leaf | .var .. | .array _ | .fn .. | .lam .. | .any | .never => none

private structure St where
  next : Nat := 0
  sub : HashMap String LTy := {}
  vars : HashMap (Lean.Name × Var) LTy := {}
  rets : HashMap Lean.Name LTy := {}
  inst : HashMap (Lean.Name × Var) (List LTy) := {}
  tvars : HashMap Lean.Name Nat := {}
  dem : HashSet String := {}
  declared : HashSet LTy := {}
  localTypes : HashSet LTy := {}
  widened : HashSet (String × LTy) := {}
  parents : Graph String := {}
  changed : HashSet String := {}
  refined : HashSet (Lean.Name × Var) := {}

private abbrev M := StateM St

private def fresh : M LTy := modifyGet fun s => (.data s!"?{s.next}" [], { s with next := s.next + 1 })

private def resolveN (s : HashMap String LTy) : Nat → LTy → Option String × LTy
  | 0, t => (none, t)
  | n + 1, t =>
    match (metaOf t).bind (fun m => s[m]?.map (m, ·)) with
    | some (m, u) => if (metaOf u).isSome then resolveN s n u else (some m, u)
    | none => (none, t)

private def resolve (s : HashMap String LTy) (t : LTy) : Option String × LTy := resolveN s s.size t

private def walk (s : HashMap String LTy) (t : LTy) : LTy := (resolve s t).2

private def zonkAt (s : HashMap String LTy) (dflt : String → LTy) : Nat → Nat → LTy → LTy
  | 0, _, t => if (metaOf t).isSome then .any else t
  | n + 1, c, t =>
    match metaOf t with
    | some _ =>
      let u := walk s t
      match metaOf u with
      | some m => (dflt m).shift c 0
      | none => (zonkAt s dflt n 0 u).shift c 0
    | none =>
      match t with
      | .data d as => if isMeta d then .any else .data d (as.map (zonkAt s dflt n c))
      | .array e => .array (zonkAt s dflt n c e)
      | .fn ps r => .fn (ps.map (zonkAt s dflt n c)) (zonkAt s dflt n c r)
      | .var i as => .var i (as.map (zonkAt s dflt n c))
      | .lam k b => .lam k (zonkAt s dflt n (c + k) b)
      | .scalar => .scalar
      | .leaf => .leaf
      | .any => .any
      | .never => .never

private def zonk (s : HashMap String LTy) (dflt : String → LTy) (n : Nat) (t : LTy) : LTy := zonkAt s dflt n 0 t

private def keep (m : String) : LTy := .data m []

private def metasIn : Nat → LTy → List String
  | 0, _ => []
  | n + 1, t =>
    match t with
    | .data c as => if as.isEmpty && isMeta c then [c] else as.flatMap (metasIn n)
    | .array e => metasIn n e
    | .fn ps r => ps.flatMap (metasIn n) ++ metasIn n r
    | .var _ as => as.flatMap (metasIn n)
    | .lam _ b => metasIn n b
    | .scalar | .leaf | .any | .never => []

private def holesIn (lf : Bool) : Nat → LTy → M LTy
  | 0, t => pure t
  | n + 1, t =>
    match t with
    | .any => fresh
    | .leaf => if lf then fresh else pure t
    | .data c as => return .data c (← as.mapM (holesIn lf n))
    | .array e => return .array (← holesIn lf n e)
    | .var i as => return .var i (← as.mapM (holesIn lf n))
    | .lam k b => return .lam k (← holesIn lf n b)
    | .fn ps r => if ps.isEmpty then pure t else return .fn (← ps.mapM (holesIn lf n)) (← holesIn lf n r)
    | .scalar | .never => pure t

private def holes (n : Nat) (t : LTy) : M LTy := holesIn false n t

private def assign (m : String) (t : LTy) : M Unit := modify fun st =>
  let parents := (metasIn tyFuel t).foldl (fun g n => g.insert n (m :: g.getD n [])) st.parents
  { st with sub := st.sub.insert m t, parents, changed := st.changed.insert m }

private def bind (m : String) (t : LTy) : M Bool := do
  let t' := zonk (← get).sub keep tyFuel t
  if (metasIn tyFuel t').contains m then return false
  assign m t'
  return true

private def closedTy : Nat → LTy → Bool
  | 0, _ => false
  | n + 1, t =>
    match t with
    | .data c as => !isMeta c && as.all (closedTy n)
    | .array e => closedTy n e
    | .fn ps r => !ps.isEmpty && ps.all (closedTy n) && closedTy n r
    | .var _ as => as.all (closedTy n)
    | .lam _ b => closedTy n b
    | .scalar | .leaf | .never => true
    | .any => false

private def promote (m : String) (t : LTy) : M Unit := do
  let s ← get
  if s.sub[m]? == some t || s.sub[m]? == some .any then return
  let candidate := s.localTypes.contains t || s.declared.contains t
  let t := if candidate && !s.widened.contains (m, t) && (metasIn tyFuel t).isEmpty then t else .any
  modify fun st => { st with widened := st.widened.insert (m, t) }
  assign m t

private def widen (G : Types) (m : String) (a b : LTy) : M Unit := do
  let s := (← get).sub
  let b := zonk s keep tyFuel b
  let t := G.lub (zonk s keep tyFuel a) b
  unless t == b do promote m t

private def demand (t : LTy) : M Unit := modify fun st => { st with dem := (metasIn tyFuel t).foldl (·.insert ·) st.dem }

private def topIn : Nat → LTy → M Unit
  | 0, _ => pure ()
  | n + 1, t => do
    let s := (← get).sub
    match resolve s t with
    | (some m, _) => promote m .any
    | (none, u) =>
      match metaOf u with
      | some m => assign m .any
      | none => for k in u.kids do topIn n k

private def top (t : LTy) : M Unit := topIn tyFuel t

private def makes : Expr → Bool
  | .ctor .. | .reuse .. | .mk _ | .vmk .. => true
  | .op (.arr op _) _ => (op matches .mkEmpty | .replicate)
  | .lit _ | .var _ | .call .. | .prim .. | .op .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .reset .. | .wide .. => false

private def flow (G : Types) : Nat → LTy → LTy → M Bool
  | 0, _, _ => pure true
  | n + 1, a, b => do
    let s := (← get).sub
    let (root, b) := resolve s b
    let a := walk s a
    if a == b || a == .never || b == .any then return true
    if let some m := root then
      let a' := zonk s keep tyFuel a
      let b' := zonk s keep tyFuel b
      if a == .any || ((metasIn tyFuel a').isEmpty && (metasIn tyFuel b').isEmpty && !G.le a' b') then
        widen G m a b
        return true
    if let some m := metaOf b then return ← bind m a
    if let some m := metaOf a then
      if (← get).dem.contains m then return ← bind m b else return true
    let ok ← (do
      match a with
      | .any =>
        top b
        return true
      | .scalar => return b != .never
      | .never => return true
      | .leaf => return false
      | .lam k e => if let .lam k' e' := b then (if k == k' then flow G n e e' else return false) else return false
      | .array e => if let .array e' := b then flow G n e e' else return false
      | .var i as =>
        if let .var j bs := b then
          if i != j || as.length != bs.length then return false
          let mut ok := true
          for p in as.zip bs do
            unless ← flow G n p.1 p.2 do ok := false
          return ok
        else return false
      | .fn ps r =>
        if let .fn qs r' := b then
          if qs.isEmpty then return true
          if ps.length != qs.length then
            if a.argTys.length != b.argTys.length || ps.isEmpty then return false
            let mut ok := true
            for p in b.argTys.zip a.argTys do
              unless ← flow G n p.1 p.2 do ok := false
            return ok
          let mut ok ← flow G n r r'
          for p in qs.zip ps do
            unless ← flow G n p.1 p.2 do ok := false
          return ok
        else return false
      | .data c as =>
        if let .data c' bs := b then
          if c == c' && as.length == bs.length then
            let mut ok := true
            for p in as.zip bs do
              unless ← flow G n p.1 p.2 do ok := false
            return ok
          else
            let s := (← get).sub
            return G.le (zonk s (fun _ => .any) tyFuel a) (zonk s (fun _ => .any) tyFuel b)
        else return false : M Bool)
    if ok then return true
    match root with
    | some m =>
      widen G m a b
      return true
    | none => return false

private def le (G : Types) (a b : LTy) : M Unit := do
  unless ← flow G tyFuel a b do
    unless (walk (← get).sub a) matches .scalar | .leaf do top b

private def leFrom (G : Types) (late : Bool) (a b : LTy) : M Unit := do
  unless late do le G a b

private def tyOf (f : Lean.Name) (y : Var) : M LTy := do return ((← get).vars[(f, y)]?).getD .any

private def opTy (f : Lean.Name) (a : Operand) : M LTy :=
  match a.cast with
  | some t => pure t
  | none => tyOf f a.var

private def setVar (f : Lean.Name) (x : Var) (t : LTy) : M Unit := modify fun s => { s with vars := s.vars.insert (f, x) t }

private def solvable (isLocal : Lean.Name → Bool) (key : Ty.Lean) : Expr → Bool
  | .call g _ | .prim g _ => isLocal g
  | .reset .. | .lit _ | .arith .. | .natCmp .. | .wide .. => false
  | .conv c _ =>
    match c.kind key with
    | .natSmall | .natBox => false
    | .box | .unbox | .rebox | .retag | .reshape => true
  | .ap .. | .pap .. | .var _ | .proj .. | .ctor .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reuse .. => true
  | .op o _ => o.place.isSome

private def leastData (G : Types) : LTy → LTy
  | .data n as =>
    match G.find n with
    | some d =>
      let cand : LTy := .data n ((d.params.zip as).map fun p => if p.1 == 0 then .never else .lam p.1 .never)
      if d.params.length == as.length && G.le cand (.data n as) then cand else .data n as
    | none => .data n as
  | .scalar => .scalar
  | .leaf => .leaf
  | .var i as => .var i as
  | .array e => .array e
  | .fn ps r => .fn ps r
  | .lam k b => .lam k b
  | .any => .any
  | .never => .never

private def calleeOf : Expr → Option Lean.Name
  | .call g _ | .prim g _ => some g
  | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none

private def signatureOf : Expr → Option Lean.Name
  | .pap g .. => some g
  | e => catchall% calleeOf e

private def initLet (c : Cx) (casts : HashSet Lean.Name) (lf : Bool) (tl : TL) (e : Expr) : M LTy := do
  if let .lit .erased := e then
    return if tl.ty == .any then .scalar else tl.ty
  if let .ctor _ _ _ _ [] := e then
    return ← holes tyFuel (leastData c.G tl.ty)
  if let .op (.arr .mkEmpty _) _ := e then
    return if isArray tl.ty then .array .never else tl.ty
  if let .pap .. := e then
    if tl.ty == .closure || tl.ty == .any then return ← fresh
  let known (g : Lean.Name) : Bool := c.decls.contains g || (c.G.sig g).isSome
  if solvable known tl.key e then holesIn (lf || (calleeOf e).any casts.contains) tyFuel tl.ty else pure tl.ty

private def initDecl (c : Cx) (opened casts : HashSet Lean.Name) (d : Decl) : M Unit := do
  let f := d.name
  let lf := casts.contains f
  let rigid := !d.tvars.isEmpty
  for q in d.params do
    let t ← if rigid || opened.contains f then pure q.2.ty else holesIn lf tyFuel q.2.ty
    demand t
    setVar f q.1 t
  let r ← if rigid then pure d.ret.ty else holesIn lf tyFuel d.ret.ty
  demand r
  modify fun s => { s with rets := s.rets.insert f r }
  for s in sites [] d.body do
    match s with
    | .bind _ x tl ct e => setVar f x (← if ct then pure tl.ty else initLet c casts lf tl e)
    | .jp _ ps => for q in ps do setVar f q.1 (← holesIn lf tyFuel q.2.ty)
    | .jmp .. | .ret _ => pure ()

private def hasVar (i : Nat) : Nat → LTy → Bool
  | 0, _ => true
  | n + 1, t =>
    match t with
    | .var j as => j == i || as.any (hasVar i n)
    | .data _ as => as.any (hasVar i n)
    | .array e => hasVar i n e
    | .fn ps r => ps.any (hasVar i n) || hasVar i n r
    | .lam .. => true
    | .scalar | .leaf | .any | .never => false

private def instAt (f : Lean.Name) (x : Var) (hid : Bool) (kinds : List Nat) (ps : List LTy) (r : LTy) : M (List LTy × LTy) := do
  if kinds.isEmpty then return (ps, r)
  let ms ← match (← get).inst[(f, x)]? with
    | some ms => pure ms
    | none => do
      let ms ← kinds.zipIdx.mapM fun p =>
        if ps.any (hasVar p.2 tyFuel) then (if p.1 == 0 then fresh else pure LTy.any)
        else pure (if hid then LTy.any else if p.1 == 0 then LTy.never else LTy.lam p.1 .never)
      modify fun s => { s with inst := s.inst.insert (f, x) ms }
      pure ms
  return (ps.map (·.inst ms), r.inst ms)

private def sigTys (f : Lean.Name) (x : Var) (ys : List Operand) : Option (List Nat × List LTy × LTy) → M (Option (List LTy × LTy))
  | some (kinds, ps, r) => do
    let s := (← get).sub
    let as ← ys.mapM fun y => do return some (walk s (← opTy f y))
    return some (← instAt f x (hides ps as r) kinds ps r)
  | none => return none

private def calleeTys (c : Cx) (f : Lean.Name) (x : Var) (g : Lean.Name) (ys : List Operand) : M (Option (List LTy × LTy)) := do
  match c.decls[g]? with
  | some gd =>
    let s ← get
    let ps := gd.params.map fun q => (s.vars[(g, q.1)]?).getD q.2.ty
    let r := (s.rets[g]?).getD gd.ret.ty
    match s.tvars[g]? with
    | none => return some (ps, r)
    | some n => return some (← instAt f x false (List.replicate n 0) ps r)
  | none => sigTys f x ys (c.G.sigs.lookup g)

private def site (c : Cx) (d : Decl) (jps : HashMap JoinId (List Var)) (first fin : Bool) (casts : HashSet Lean.Name) (late : Var → Bool) : Site → M Unit
  | .bind K x _ ct e => do
    if ct then return
    let f := d.name
    let tx ← tyOf f x
    let applySig (sig : Option (List LTy × LTy)) (cast : Bool) (ys : List Operand) : M Unit := do
      if let some (ps, r) := sig then
        for p in ys.zip ps do
          leFrom c.G (late p.1.var) (← opTy f p.1) p.2
        leFrom c.G (first && cast) r tx
        let s := (← get).sub
        let r' := zonk s keep tyFuel r
        let t' := zonk s keep tyFuel tx
        if closedTy tyFuel r' && r' != t' && c.G.le r' t' then
          setVar f x r'
          modify fun s => { s with refined := s.refined.insert (f, x) }
      else if fin then top tx
    match e with
    | .call g ys | .prim g ys => applySig (← calleeTys c f x g ys) (casts.contains g) ys
    | .pap g _ _ ys =>
      if let some (ps, r) ← calleeTys c f x g ys then
        for p in ys.zip ps do
          le c.G (← opTy f p.1) p.2
        if c.decls.contains g then le c.G (LTy.arrow (ps.drop ys.length) r) tx else if fin then top tx else pure ()
      else if fin then top tx
    | .ap g ys =>
      let tf := zonk (← get).sub keep tyFuel (← opTy f g)
      if let some u := tf.applied ys.length then
        for p in ys.zip tf.argTys do
          le c.G (← opTy f p.1) p.2
        le c.G u tx
      else if fin then top tx
    | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. =>
      let s ← get
      let z (t : LTy) : LTy := zonk s.sub keep tyFuel t
      let look (y : Var) : Option TL := (c.vars[(f, y)]?).map fun r => r.withTy (z ((s.vars[(f, y)]?).getD r.ty))
      let mut inflow := false
      for p in opEdges c.G c.cfg look K x e do
        let ty ← opTy f p.1
        match p.2 with
        | .same =>
          le c.G ty tx
          inflow := true
        | .child st =>
          if let some u := c.G.step (zonk (← get).sub keep tyFuel ty) st then
            le c.G u tx
            inflow := true
        | .part st => if let some u := c.G.step (zonk (← get).sub keep tyFuel tx) st then leFrom c.G (late p.1.var) ty u
      if fin && !inflow then
        unless makes e && (metaOf (walk (← get).sub tx)).isNone do top tx
    | .op o ys => applySig (← sigTys f x ys o.place) false ys
  | .jp .. => pure ()
  | .jmp j ys => do
    for p in (jps.getD j []).zip ys do
      le c.G (← opTy d.name p.2) (← tyOf d.name p.1)
  | .ret r => do
    le c.G (← opTy d.name r) (((← get).rets[d.name]?).getD .any)

private def lits (ss : List Site) : HashSet Var :=
  ss.foldl (fun s st =>
    match st with
    | .bind _ x _ _ e => if e matches .lit _ then s.insert x else s
    | .jp .. | .jmp .. | .ret _ => s) {}

private structure Task where
  decl : Decl
  jps : HashMap JoinId (List Var)
  late : HashSet Var
  atSite : Site

private def tasks (casts : HashSet Lean.Name) (ds : List Decl) : Array Task := Id.run do
  let mut out := #[]
  for d in ds do
    let ss := sites [] d.body
    let late := if casts.contains d.name then lits ss else {}
    let jps := ss.foldl (fun m s => match s with
      | .jp j ps => m.insert j (ps.map (·.1))
      | .bind .. | .jmp .. | .ret .. => m) ({} : HashMap JoinId (List Var))
    for s in ss do
      unless s matches .jp .. do out := out.push ⟨d, jps, late, s⟩
  return out

private def Task.run (c : Cx) (casts : HashSet Lean.Name) (first fin : Bool) (t : Task) : M Unit :=
  site c t.decl t.jps first fin casts (fun x => first && t.late.contains x) t.atSite

private structure Readers where
  metas : HashMap String (List Nat) := {}
  vars : HashMap (Lean.Name × Var) (List Nat) := {}

private def Readers.of (c : Cx) (jobs : Array Task) (s : St) : Readers :=
  jobs.zipIdx.foldl (fun r (task, i) =>
    let f := task.decl.name
    let watch (r : Readers) (t : LTy) :=
      { r with metas := (metasIn tyFuel t).foldl (fun m x => m.insert x (i :: m.getD x [])) r.metas }
    let result (r : Readers) (g : Lean.Name) := watch r (s.rets.getD g .any)
    let binder (r : Readers) (x : Var) :=
      let k := (f, x)
      watch { r with vars := r.vars.insert k (i :: r.vars.getD k []) } (s.vars.getD k .any)
    let operand (r : Readers) (a : Operand) := binder r a.var
    match task.atSite with
    | .bind _ x _ _ e =>
      let r := (s.inst.getD (f, x) []).foldl watch (binder (e.ops.foldl operand r) x)
      match (signatureOf e).bind (c.decls[·]?) with
      | none => r
      | some d => d.params.foldl (fun r p => watch r (s.vars.getD (d.name, p.1) p.2.ty)) (result r d.name)
    | .jmp j ys => (task.jps.getD j []).foldl binder (ys.foldl operand r)
    | .ret y => result (operand r y) f
    | .jp .. => r) {}

private def Readers.dirty (r : Readers) (s : St) : Array Nat :=
  let affected := Graph.reach s.parents s.changed.toList
  let ids := affected.fold (fun (ids : HashSet Nat) m => ids.insertMany (r.metas.getD m [])) {}
  let ids := s.refined.fold (fun ids v => ids.insertMany (r.vars.getD v [])) ids
  ids.toArray.qsort (· < ·)

private def settle (c : Cx) (casts : HashSet Lean.Name) (jobs : Array Task) (readers : Readers)
    (start : Nat) (fin : Bool) (s : St) : St :=
  let height := (s.next - start) * (s.declared.size + s.localTypes.size + 2)
  let remaining (s : St) := height - (s.sub.size + s.widened.size)
  let measure (s : St) := remaining s * (jobs.size + 1) + jobs.size
  let rec run (left : Nat) (pending : Array Nat) (s : St) : St :=
    let step : M Unit := do
      for i in pending do
        if let some task := jobs[i]? then task.run c casts false fin
    let s := (step.run { s with changed := {}, refined := {} }).2
    let next := if s.changed.isEmpty then left - s.refined.size else measure s
    if _h : next < left then run next (readers.dirty s) s else s
  termination_by left
  let pending := if fin || !casts.isEmpty then Array.range jobs.size else readers.dirty s
  run (measure s) pending s

private def finish (c : Cx) (comp : List Decl) : M Unit := do
  let s ← get
  let z (t : LTy) : LTy := zonk s.sub keep tyFuel t
  let mut gens : HashMap Lean.Name (List String) := {}
  for d in comp do
    let f := d.name
    let ty (x : Var) (r : LTy) : LTy := z ((s.vars[(f, x)]?).getD r)
    let rt := z ((s.rets[f]?).getD d.ret.ty)
    let cand := ((d.params.flatMap fun q => metasIn tyFuel (ty q.1 q.2.ty)) ++ metasIn tyFuel rt).eraseDups
    let asVar (t : LTy) : LTy := zonk {} (fun _ => .var 0 []) tyFuel t
    let bad := (Decl.binders d).foldl (fun acc q =>
      let t := ty q.1 q.2.ty
      if laysB c.G true laysFuel (asVar t) q.2.lay then acc else acc ++ metasIn tyFuel t) (if laysB c.G true laysFuel (asVar rt) d.ret.lay then [] else metasIn tyFuel rt)
    gens := gens.insert f (if d.tvars.isEmpty then cand.filter (!bad.contains ·) else [])
  let sub := s.sub
  let dem := s.dem
  for d in comp do
    let f := d.name
    let gen := gens.getD f []
    let dflt (m : String) : LTy :=
      match gen.idxOf? m with
      | some i => .var i []
      | none => if dem.contains m then .any else .never
    let fin (t : LTy) : LTy := zonk sub dflt tyFuel t
    for q in Decl.binders d do
      modify fun st => { st with vars := st.vars.modify (f, q.1) fin }
    modify fun st => { st with rets := st.rets.modify f fin, tvars := if d.tvars.isEmpty then st.tvars.insert f gen.length else st.tvars }

private def comps (P : Program) : Array (List Lean.Name) :=
  let g : HashMap Lean.Name (List Lean.Name) := P.decls.foldl (fun m d => m.insert d.name (dedup ((sites [] d.body).flatMap fun s =>
    match s with
    | .bind _ _ _ _ e => (signatureOf e).toList
    | .jp .. | .jmp .. | .ret _ => []))) {}
  (Graph.sccs g (P.decls.map (·.name))).map (·.mergeSort Lean.Name.quickLt)

private def candidates (ts : HashSet LTy) (t : LTy) : HashSet LTy :=
  if ts.contains t then ts else
  let ts := ts.insert t
  match t with
  | .array e | .lam _ e => candidates ts e
  | .var _ as | .data _ as => as.attach.foldl (fun ts x => candidates ts x.val) ts
  | .fn ps r => ps.attach.foldl (fun ts x => candidates ts x.val) (candidates ts r)
  | .scalar | .leaf | .never | .any => ts
termination_by sizeOf t
decreasing_by all_goals first | decreasing_trivial | (have := List.sizeOf_lt_of_mem x.property; simp; omega)

private def solve (cfg : Cfg) (P : Program) : St :=
  let c := Cx.of P cfg true
  let opened := c.opened
  let casts : HashSet Lean.Name := P.casts.foldl (·.insert ·) {}
  let run : M Unit := do
    for d in P.decls do
      unless d.tvars.isEmpty do modify fun s => { s with tvars := s.tvars.insert d.name d.tvars.length }
    for comp in comps P do
      let ds := comp.filterMap (c.decls[·]?)
      let localTypes := ds.foldl (fun ts d => d.foldBinders (fun ts _ t => candidates ts t.ty) (candidates ts d.ret.ty)) ({} : HashSet LTy)
      modify fun s => { s with localTypes, widened := {}, sub := {}, parents := {}, changed := {}, refined := {}, inst := {}, dem := {} }
      let start := (← get).next
      for d in ds do initDecl c opened casts d
      let jobs := tasks casts ds
      for job in jobs do job.run c casts true false
      let readers := Readers.of c jobs (← get)
      for fin in [false, true] do
        modify (settle c casts jobs readers start fin)
      finish c ds
  (run.run { declared := c.G.insts.foldl candidates {} }).2

end Solve

def elaborate (cfg : Cfg) (P : Program) : Program :=
  let s := Solve.solve cfg P
  P.mapDecls fun d =>
    let f := d.name
    let T (x : Var) (tl : TL) : TL :=
      match s.vars[(f, x)]? with
      | some t => tl.withTy t
      | none => tl
    { d.mapTL T with
             tvars := if d.tvars.isEmpty then List.replicate (s.tvars.getD f 0) 0 else d.tvars
             ret := (match s.rets[f]? with
               | some t => d.ret.withTy t
               | none => d.ret) }

end Hpl.Place

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def «import» : Pass Unit Unit {} {} where
  name := "import"
  enabled c := !c.flags.off .untyped
  finish := .snapS
  run _ _ p := return (.out (Place.castify {} (Place.elaborate {} p)).1, ())

end Hpl.Pipeline.Passes
