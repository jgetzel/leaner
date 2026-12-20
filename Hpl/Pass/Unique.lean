module

public import Hpl.Pass.PassM
public import Hpl.Pass.RC
import Hpl.Pass.RCTab
import Gear.CText
import Hpl.Base.Target
import Hpl.Front.PrimSym
import Hpl.Front.CodeKit
import Hpl.Front.IR.ImagePlan
public import Gear.Fix
import Std.Data.HashMap.AdditionalOperations
public import Hpl.Pass.Unique.Walk
public import Hpl.Pass.Unique.Lattice
public import Hpl.Pass.Unique.Diag
public import Hpl.Pass.Unique.State
public import Hpl.Pass.Unique.Join
public import Hpl.Pass.Unique.RedArg
public import Hpl.Pass.Unique.Roots
public import Hpl.Front.PrimSym
public import Hpl.Pass.Operands
import Hpl.Front.IR.Names
open Gear

public section

namespace Hpl.Unique

open Std

def ofNatOp (f : Lean.Name) : Bool := (Prim.convOp? f).any fun (s, d) => s == .nat && [.u8, .u16, .u32, .usize, .i8, .i16, .i32, .i64, .f32].contains d

def cName (e : ExtFn) : String :=
  match e.kind with
  | .standard c => c
  | .inline p => (p.takeWhile CText.idCharC).toString
  | .lean .. | .hpl .. | .const .. | .static .. | .cffi .. => ""

def entry? (e : ExtFn) : Option Entry :=
  if isCopy e.name then some ⟨[.borrow], .excl, .copy⟩ else
  if (spineCopy? e.name).isSome then some ⟨[.owned], .excl, .copy⟩ else
  Prim.uniq? ((Prim.native? e.name).getD (cName e))

def opEntry? (o : HplOp) : Option Entry := o.uniq?

def rolesWith (params : List ExtParam) (en : Option Entry) : List Own :=
  let ne := params.filter (!·.erased)
  let tr := match en with
    | some en => if en.roles.length == ne.length then en.roles else ne.map fun p => if p.borrow then .retain else .owned
    | none => ne.map fun p => if p.borrow then .retain else .owned
  let rec go : List ExtParam → List Own → List Own
    | [], _ => []
    | p :: ps, rs =>
      if p.erased then .erased :: go ps rs
      else match rs with
        | r :: rs => (if r == .borrow && !p.borrow then .owned else r) :: go ps rs
        | [] => .owned :: go ps []
  go params tr

def roles (e : ExtFn) : List Own := rolesWith e.params (entry? e)

def opRoles (o : HplOp) : Option (List Own) := o.sig?.map fun s => rolesWith s.params (opEntry? o)

def firstUse (x : Var) (jb : HashMap JoinId (Code × Nat)) (n : Nat) (c : Code) : Option Nat :=
  (go (size c + jb.size + 1) jb n c).run' {}
where
  step (sub : Option (HashMap JoinId (Code × Nat) → Nat → Code → StateM (HashSet JoinId) (Option Nat))) :
      HashMap JoinId (Code × Nat) × Nat → Code → Code.F (Code × (HashMap JoinId (Code × Nat) × Nat → StateM (HashSet JoinId) (Option Nat))) →
        StateM (HashSet JoinId) (Option Nat) := fun (jb, n) _ fc => match fc with
    | .let _ _ _ e (_, k) => if (Expr.vars e).contains x then pure (some n) else k (jb, n + 1)
    | .jp j _ _ (b, _) (_, k) => k (jb.insert j (b, n + 1), n + 1 + size b)
    | .jmp j xs => do
      if xs.any (·.var == x) then return some n
      let some (b, m) := jb.get? j | return none
      if (← get).contains j then return none
      match sub with
      | none => return none
      | some sub =>
        modify (·.insert j)
        sub jb m b
    | .cases y alts d => do
      if y.var == x then return some n
      let mut m := n + 1
      let mut r : Option Nat := none
      for a in alts do
        let v ← a.2.2 (jb, m)
        r := match r, v with | some u, some v => some (min u v) | some u, none => some u | none, v => v
        m := m + size a.2.1
      match d with
      | some (_, a) =>
        let v ← a (jb, m)
        r := match r, v with | some u, some v => some (min u v) | some u, none => some u | none, v => v
      | none => pure ()
      return r
    | .ret y => pure (if y.var == x then some n else none)
    | .unreachable => pure none
    | .inc _ _ (_, k) | .dec _ (_, k) => k (jb, n)
  go : Nat → HashMap JoinId (Code × Nat) → Nat → Code → StateM (HashSet JoinId) (Option Nat)
  | 0, jb, n, c => Code.walkP (step none) (jb, n) c
  | fuel + 1, jb, n, c => Code.walkP (step (some (go fuel))) (jb, n) c

private def arrayRole (op : AOp) (el : Ty) (i : Nat) : Own :=
  if RC.aopOwned el op i then
    if op.writeArg == some i then .target else .owned
  else if ((op.uniq .arr).bind (·.roles[i]?)) == some .retain then .retain
  else .borrow

def retainedBy (ds : HashMap Lean.Name Decl) (r : Retains) (ext : Lean.Name → Option ExtFn) : Operands.Role → Bool
  | .arg (.call g) i => match ds[g]? with
    | some gd => match gd.formals[i]? with
      | some p => !p.borrowed || ((r.getD g []).getD i false)
      | none => true
    | none => true
  | .arg (.prim f) i => match ext f with
    | some e => ((roles e)[i]?).any fun ro => ro != .borrow && ro != .erased
    | none => true
  | .arg (.op (.arr op el)) i => arrayRole op el i != .borrow
  | .arg (.op o) i => match opRoles o with
    | some rs => (rs[i]?).any fun ro => ro != .borrow && ro != .erased
    | none => true
  | .alias | .field _ | .elem _ | .captured | .token | .moved _ | .conv .box | .conv .rebox | .conv .retag | .conv .reshape | .sub (some _) _ => true
  | .part _ | .sub none _ | .conv .unbox | .conv .natSmall | .conv .natBox | .read => false

private def derives (t : Place.TL) : Operands.Role → Bool
  | .part (.obj _) => true
  | .sub .. | .conv .unbox => t.lay.holds
  | .part (.usize _) | .part (.scalar ..) | .alias | .arg .. | .field _ | .elem _ | .captured | .token | .moved _ | .conv .box | .conv .natSmall | .conv .natBox | .conv .rebox | .conv .retag | .conv .reshape | .read => false

private def retainedVars (ds : HashMap Lean.Name Decl) (r : Retains) (ext : Lean.Name → Option ExtFn) (c : Code) : VarSet := Id.run do
  let mut joins : HashMap JoinId (Array (Option Var)) := {}
  let mut back : Graph Var := {}
  let mut roots : List Var := []
  for node in c.nodes do
    match node with
    | .let y t _ e _ =>
      for (x, ro) in e.operands do
        if retainedBy ds r ext ro then roots := x.var :: roots
        else if derives t ro then back := back.insert y (x.var :: back.getD y [])
    | .jp j ps ct _ _ =>
      joins := joins.insert j ((ps.zip ct.params).map fun ((q, _), (n, _)) => if n == 0 then some q else none).toArray
    | .jmp j xs =>
      let ps := joins.getD j #[]
      for x in xs, i in [:xs.length] do
        match ps[i]?.join with
        | some q => back := back.insert q (x.var :: back.getD q [])
        | none => roots := x.var :: roots
    | .ret x => roots := x.var :: roots
    | .cases .. | .unreachable | .inc .. | .dec .. => pure ()
  return Graph.reach back roots

def callsOf (b : Code) : List Lean.Name := b.collect fun
  | .let _ _ _ (.call g _) _ => [g]
  | _ => []

def retainsStep (p : Program) (ds : HashMap Lean.Name Decl) (r : Retains)
    (ext : Lean.Name → Option ExtFn := fun f => p.ext? f) (active : Lean.Name → Bool := fun _ => true) : Retains :=
  p.decls.foldl (init := {}) fun m d =>
    if !active d.name then m.insert d.name (r.getD d.name []) else
    let kept := if !d.formals.any (·.borrowed) then {} else retainedVars ds r ext d.body
    m.insert d.name (d.formals.map fun p => p.borrowed && kept.contains p.x)

def retainsAndCalls (p : Program) : Retains × HashMap Lean.Name (List Lean.Name) :=
  let (ds, ex) := Ctx.index p
  let callees : HashMap Lean.Name (List Lean.Name) := p.decls.foldl (init := {}) fun m d => m.insert d.name (callsOf d.body)
  let step (s : Retains × Option (HashSet Lean.Name)) :=
    let (r, prev) := s
    let active (g : Lean.Name) := prev.all fun dirty => (callees.getD g []).any dirty.contains
    let r' := retainsStep p ds r (ex[·]?) active
    let dirty : HashSet Lean.Name := p.decls.foldl (init := {}) fun a d =>
      if r'.getD d.name [] == r.getD d.name [] then a else a.insert d.name
    if dirty.isEmpty then s else (r', some dirty)
  let unset (s : Retains × Option (HashSet Lean.Name)) :=
    s.1.fold (fun n _ ps => n + ps.count false) 0
  let (r, _) := Fix.shrink unset step (step ({}, none))
  (r, callees)

def retains (p : Program) : Retains := (retainsAndCalls p).1

section
variable [PendingChildren]

private def valueState (x : Var) (busy : LiveSet) : M St := do
  if (← read).tagged.contains x then return top
  cur x busy

private def demand (n : Nat) (x : Var) (cs : List Bool) (fields : List Nat) (others : Bool) (after busy : LiveSet) (k : Option (Code × Nat))
    (why : Reason) (sp : List (List (Nat × List Nat)) := []) : M Unit := do
  let c ← read
  if !tracked c x then return
  if others && !c.tagged.contains x then
    diag .aliasedArg n x s!"{why} needs {nm c x} unique, but it is also another argument of the same call"
      (copyFix c n x) (other := (toString (site c n), "the same call"))
  else if after.contains x && !c.tagged.contains x then
    let u := k.bind fun (k, m) => firstUse x c.jbody m k
    let at_ := u.map (toString <| site c ·) |>.getD "a later node"
    diag .usedAfterConsume n x s!"{why} consumes {nm c x}, but it is used again at {at_}"
      (copyFix c n x) (other := (at_, s!"later use of {nm c x}")) (hint := s!"move the use at {at_} before {site c n} (reads before the consumption)")
  else
    match ← valueState x busy with
    | .uniq sp0 fs =>
      for (p, b) in path cs do
        if b then
          match at? (.uniq sp0 fs) p with
          | some (.uniq _ _) => pure ()
          | some (.sh o) => notUnique n x o s!"{why} (component {p})"
          | _ => notUnique n x { id := .field, node := n, what := s!"its component {p} is not known to be unique" } s!"{why} (component {p})"
      for i in fields do
        match fs.lookup i with
        | some (.uniq _ _) => pure ()
        | some (.sh o) => notUnique n x o s!"{why} (field {i})"
        | _ => notUnique n x { id := .field, node := n, what := s!"its field {i} is not known to be unique" } s!"{why} (field {i})"
      for (rec, p) in sp.zip (if cs.isEmpty then [[]] else (path cs).map (·.1)) do
        if let some s@(.uniq _ _) := at? (.uniq sp0 fs) p then
          if !rec.isEmpty && !spineOk rec s then
            notUnique n x (spineWhy rec (toString (nm c x)) n s) s!"{why}{if p.isEmpty then "" else s!" (component {p})"}"
    | .pend _ _ _ _ o => notUnique n x { o with what := reason!"{o.what}, and that value still holds it at {site c n}" } (toString why)
    | .sh o => notUnique n x o (toString why)
  discard <| consume n x (others || after.contains x) busy

private def isBigLit : Lit → Bool
  | .nat n => n ≥ 2 ^ 63
  | _ => false

private def retainArg (R : Rules) (n : Nat) (y : Var) (callee : Reason) : M Unit := do
  unless R.retains do return
  lentUse n y
  let c ← read
  match (← get).st.get? y with
  | some (.uniq _ _) | some (.pend ..) =>
    let o : Origin := { id := .retained, node := n, what := reason!"{nm c y} is passed borrowed to {callee} at {site c n}, which may keep a reference" }
    shareField y o
    demote y n
    setSt y (.sh o)
  | _ => pure ()

private def callArgWith (R : Rules) (n : Nat) (g : Lean.Name) (gd : Decl) (ys : List Var) (after busy : LiveSet) (k : Code) (yi : Var × Nat) (at_ : Option Var := none) : M Unit := do
  let c ← read
  let (y, i) := yi
  if !tracked c y then return
  let others := ys.count y > 1
  let some p := gd.formals[i]? | return
  if ((c.inferP.getD g []).getD i none).isSome then
    let st ← if c.tagged.contains y then pure top else if others || after.contains y then pure shUnknown else
      (match ← cur y busy with | .uniq sp fs => pure (.uniq sp fs) | _ => pure shUnknown)
    modify fun s => { s with calls := s.calls.push (g, i, st) }
  let m := p.mode.getD {}
  let offered ← if at_.isNone || others || after.contains y || p.borrowed then pure false else
    (match ← cur y busy with | .uniq .. => pure true | _ => pure false)
  let offer : M Unit := match at_ with
    | some x => if offered then modify fun s => { s with offers := s.offers.push (x, g, i) } else pure ()
    | none => pure ()
  if demands m then
    if ((ys.take i).zipIdx.any fun (z, j) => z == y && (gd.formals[j]?.bind (·.mode)).any demands) then return
    let d0 := (← get).diags.size
    demand n y (if m.unique then [] else m.comps) m.fields others (if R.liveAfter then after else {}) busy (some (k, n + 1)) reason!"parameter {i} of {g} (unique) at {site c n}" m.spine
    if let some cause := (← get).diags[d0]? then
      modify fun s => { s with failures := s.failures.push (.argument g i at_ cause) }
    else offer
  else if p.borrowed then
    if (c.retains.getD g []).getD i true then retainArg R n y g
  else
    offer
    discard <| consume n y (after.contains y || others) busy


structure LetCx where
  R : Rules
  n : Nat
  x : Var
  after : LiveSet
  busy : LiveSet
  k : Code

private def LetCx.consume (L : LetCx) (y : Var) (uses : Nat) : M St := Unique.consume L.n y (L.after.contains y || uses > 1) L.busy

private def litSt (L : LetCx) (l : Lit) : M St := do
  let c ← read
  let n := L.n
  let x := L.x
  match l with
  | .boxed .. | .static .. => pure (.sh { id := .global, node := n, what := reason!"{nm c x} is a static literal (persistent)" })
  | .bool .. | .int .. | .f64 _ | .f32 _ | .nat _ | .erased | .str _ =>
    if l matches .str _ then noAllocErr .noAllocAlloc n fun loc => (s!"a string literal is allocated at {loc}", "move the literal out of the function")
    if isBigLit l then noAllocErr .noAllocBignum n fun loc => (s!"a big `Nat` literal is allocated at {loc}", "a fixed-width type")
    if l matches .str _ then pure (.sh { id := .global, node := n, what := reason!"{nm c x} is a string literal (a static persistent object)", ref := nm c x })
    else if isBigLit l then pure (.sh { id := .global, node := n, what := reason!"{nm c x} is a big Nat literal (a static persistent object)", ref := nm c x })
    else pure (.uniq none [])

private def ctorSpine? (c : Ctx) (t : Place.TL) : Option Spine := do
  if let .adt n := t.lay then return (← c.p.adt? n).spine
  guard (t.lay == .obj)
  objectSpine? c.data t.key

private def ctorSt (L : LetCx) (t : Place.TL) (cidx size usize ssize : Nat) (fs : List (Slot × Operand)) : M St := do
  let c ← read
  let n := L.n
  if size + usize + ssize > 0 then
    layoutAllocErr .noAllocAlloc n fun loc => (s!"a constructor is allocated at {loc}", "reuse a consumed value of the same type (M3d)")
  let mut cs := []
  for (sl, y) in fs do
    let s ← L.consume y.var (fs.countP (·.2.var == y.var))
    if let .obj i := sl then cs := cs ++ [(i, truncWith c.inferWidth.isSome 2 s)]
  let valid (r : Spine) := (r.lookup cidx).any fun sl => sl.all fun i => (cs.lookup i).any (spineOk r)
  let sp := if cs.isEmpty then some [] else
    match ctorSpine? c t with
    | some r => if valid r then some r else none
    | none =>
      let inherited := cs.filterMap fun (i, s) => match s with
        | .uniq (some r) _ => if recSlot r (some cidx) i && valid r then some r else none
        | _ => none
      match inherited with
      | r :: rs => if rs.all (· == r) then some r else none
      | [] => none
  let fs := match sp with
    | some r@(_ :: _) => cs.filter fun (i, s) =>
        ((r.lookup cidx).getD []).contains i || !(r.any (·.2.contains i)) || spineOk r s
    | _ => cs
  pure (.uniq sp fs)

private def projSt (L : LetCx) (proj : Bool) (i : Nat) (y : Var) : M St := do
  let c ← read
  let n := L.n
  let x := L.x
  let o : Origin := { id := .field, node := n, what := reason!"{nm c x} is field {i} of {nm c y}, read at {site c n}" }
  match ← linked y with
  | .uniq sp fs => match fs.lookup i with
    | some (.uniq sc cs) => pure (.pend y i sc cs o)
    | some (.sh o') => pure (.sh o')
    | _ => match sp with
      | some [] => if c.inferWidth.isSome then pure (.pend y i (some []) [] o) else pure (.sh o)
      | some r@(_ :: _) =>
        if proj && recSlot r (c.tags.get? y) i then pure (.pend y i (some r) [] o) else
        if proj && (c.tags.get? y).isNone && r.any (·.2.contains i) then
          modify fun s => { s with st := shareUp o x y [i] (s.st.size + 1) s.st }
        pure (.sh o)
      | _ => pure (.sh o)
  | _ => pure (.sh o)

private def LetCx.released (L : LetCx) : Option Var := match L.k with
  | .dec y _ => some y
  | _ => none

private def notUniqueConv (L : LetCx) (y : Var) : M St := do
  let c ← read
  pure (.sh { id := .call, node := L.n, what := reason!"{nm c L.x} is a layout conversion of {nm c y}, which is not unique" })

private def aliasConvSt (L : LetCx) (y : Var) (u : ImagePlan.Use) : M St := do
  lentUse L.n y
  let c ← read
  let s ← cur y L.busy
  let o : Origin := { id := .alias, node := L.n, what := reason!"{nm c y} and its conversion {nm c L.x} at {site c L.n} are the same object", arg := nm c y }
  if tracked c y then
    shareField y o
    demote y L.n
    setSt y (.sh o)
  pure (match u.owns, s with | true, .uniq sp fs => .uniq sp fs | _, .sh o' => .sh o' | _, _ => .sh o)

private def sharePaths (L : LetCx) (y : Var) (paths : List (List Nat)) : M Unit := do
  if paths.isEmpty then return
  lentUse L.n y
  let c ← read
  let o : Origin := { id := .alias, node := L.n, what := reason!"{nm c y} shares a field with its conversion {nm c L.x} at {site c L.n}", arg := nm c y }
  modify fun s => { s with st := paths.foldl (fun m path => shareUp o L.x y path (m.size + 1) m) s.st }

private def structConvSt (L : LetCx) (u : ImagePlan.Use) (r : Rec) (y : Var) : M St := do
  let source ← cur y L.busy
  if r.lean == .array then
    return ← match source with
      | .uniq sp fs => pure (if u.owns then .uniq sp fs else .uniq none [])
      | _ => notUniqueConv L y
  let c ← read
  let policy := ImagePlan.Policy.native c.shaped.get
  let actions := policy.members u.slot r
  unless u.owns && (source matches .uniq ..) do
    sharePaths L y (actions.flatMap (ImagePlan.Field.retained policy u.dir))
  let moved ← match source with
    | .uniq _ fs => pure (if u.owns then fs else [])
    | _ => if u.dir == .box then return ← notUniqueConv L y else pure []
  let memo := c.shares.get.scope u.ty
  let fields := actions.filterMap fun f => do
    let (src, dst) ← f.indices? u.dir
    if f.step.leg == .keep then return (dst, ← moved.lookup src)
    if u.dir == .unbox && (f.step.ty matches .struct ..) then return (dst, St.uniq none [])
    guard (f.step.leg == .image && !memo && (f.step.ty matches .arr _))
    return (dst, St.uniq none [])
  return .uniq none fields

private def movedCell (a : AdtInfo) (d : ImagePlan.Dir) (cases : List (List ImagePlan.Cell)) (source : St) : St := Id.run do
  let .uniq sp fs := source | return shUnknown
  let before := a.spine (d == .unbox)
  let after := a.spine (d == .box)
  if !before.isEmpty && !after.isEmpty && sp == some before && spineOk before source then return spineSt after
  let moved (fields : List ImagePlan.Cell) : St :=
    .uniq none <| fields.filterMap fun f => do
      let (src, dst) ← f.forward? d
      return (dst, ← fs.lookup src)
  let r :: rs := cases | return .uniq none []
  return rs.foldl (fun s r => meetU s (moved r)) (moved r)

private def freshSpine? (c : Ctx) (a : AdtInfo) (d : ImagePlan.Dir) (policy : ImagePlan.Policy) : Option Spine := do
  let t := Ty.adt a.name
  let spine := a.spine (d == .box)
  guard (!spine.isEmpty && !a.byValue)
  guard (a.ctors.all fun r => (policy.cells r).2.all fun f => f.step.ty != t || f.step.leg == .image)
  guard (!c.shares.get.scope t)
  return spine

private def refConvSt (L : LetCx) (u : ImagePlan.Use) (y : Var) : M St := do
  let c ← read
  let policy := ImagePlan.Policy.native (if u.ty matches .adt _ then c.shaped.get else {})
  if (u.root policy).leg == .keep then return ← aliasConvSt L y u
  let .adt a := u.ty | return .uniq none []
  let some adt := c.p.adt? a | return ← aliasConvSt L y u
  let source ← cur y L.busy
  let cases := (ImagePlan.ctors c.tags[y]? adt).map fun r => (policy.cells r).2
  if u.owns && (source matches .uniq ..) then
    return match movedCell adt u.dir cases source with
      | .uniq none fs => .uniq (freshSpine? c adt u.dir policy) fs
      | s => s
  sharePaths L y (cases.flatMap fun fs => fs.flatMap (ImagePlan.Field.cellRetained policy u.dir))
  if let some spine := freshSpine? c adt u.dir policy then return spineSt spine
  if source matches .uniq .. then return .uniq none []
  notUniqueConv L y

private def mkSt (L : LetCx) (ys : List Operand) : M St := do
  let c ← read
  let mut cs := []
  for (y, i) in ys.zipIdx do
    let s ← L.consume y (ys.countP (·.var == y.var))
    if tracked c y then cs := cs ++ [(i, truncWith c.inferWidth.isSome 2 s)]
  pure (.uniq none cs)

private def aopSt (L : LetCx) (op : AOp) (el : Ty) (ys : List Operand) : M St := do
  let c ← read
  let n := L.n
  let mut target := none
  for y in ys, i in [:ys.length] do
    match arrayRole op el i with
    | .target =>
      let s ← L.consume y (ys.countP (·.var == y.var))
      noteTgt L.x y s
      target := some s
    | .owned => discard <| L.consume y (ys.countP (·.var == y.var))
    | .retain => if tracked c y then retainArg L.R n y "an array operation"
    | .borrow | .erased => pure ()
  if let some s := target then return s
  if op matches .replicate | .mkEmpty then return .uniq none []
  return .sh { id := .field, node := n, what := reason!"{nm c L.x} is an element read at {site c n}; the array still holds it" }

private def boxSt (L : LetCx) (t : Ty) : M St := do
  if t matches .u64 | .usize | .f64 | .f32 then
    layoutAllocErr .noAllocBox L.n fun loc => (s!"a {t.show} is boxed (allocated) at {loc}", "use FloatArray or an M2 contiguous array")
  pure (.uniq none [])

private def papSt (L : LetCx) (ys : List Operand) : M St := do
  noAllocErr .noAllocAlloc L.n fun loc => (s!"a closure is allocated at {loc}", "pass a function instead of a closure")
  for y in ys do discard <| L.consume y (ys.countP (·.var == y.var))
  pure (.uniq none [])

private def apSt (L : LetCx) (f : Operand) (ys : List Operand) : M St := do
  let c ← read
  let n := L.n
  noAllocErr .noAllocCall n fun loc => (s!"a closure is applied at {loc} (unknown code)", "call a known `@[no_alloc]` function")
  for y in f :: ys do discard <| L.consume y ((f :: ys).countP (·.var == y.var))
  pure (.sh { id := .call, node := n, what := reason!"{nm c L.x} is the result of applying a closure at {site c n}" })

private def callSt (L : LetCx) (g : Lean.Name) (ys : List Operand) : M St := do
  let c ← read
  let n := L.n
  let x := L.x
  let some gd := c.decl? g | pure (.sh { id := .call, node := n, what := reason!"{g} is unknown" })
  if !c.nbRoot.contains c.d.name && !gd.noAlloc then
    noAllocErr .noAllocCall n fun loc => (s!"{g} is called at {loc} and is not `@[no_alloc]`", s!"mark {g} `@[no_alloc]`")
  let vs := ys.map (·.var)
  for yi in vs.zipIdx do callArgWith L.R n g gd vs L.after L.busy L.k yi (some x)
  if gd.once then pure (.sh { id := .global, node := n, what := reason!"{nm c x} is the closed term {g}, computed once (persistent)" }) else
  match c.inferR.getD g none with
  | some r => pure r
  | none => pure (modeSt gd.rmode (.sh { id := .call, node := n, what := reason!"{nm c x} is the result of {g} at {site c n}, whose result is not `unique`" }))

private def primAlloc (L : LetCx) (s : OpSig) (en : Option Entry) (ext : Option ExtFn) : M Unit := do
  let f := s.name
  let c ← read
  unless c.nbRoot.contains c.d.name do return
  let n := L.n
  match en with
  | some en =>
    if en.alloc == .alloc then noAllocErr .noAllocAlloc n fun loc => (s!"{f} allocates at {loc}", "preallocate in the caller")
    if en.alloc == .grow then noAllocErr .noAllocGrow n fun loc => (s!"{f} may grow (allocate) at {loc}", "preallocate and use `set!`")
    if en.alloc == .copy then noAllocErr .noAllocCopy n fun loc => (s!"`copy` at {loc} may allocate", "move the `copy` to the caller")
  | none =>
    if let some ex := ext then
      if ofNatOp f then return
      match ex.kind with
      | .const .. | .static .. => return
      | .lean _ => return ← noAllocErr .noAllocCall n fun loc => (s!"{f} (Lean-compiled code) is called at {loc}", s!"compile {f} with hpl and mark it `@[no_alloc]`")
      | .hpl .. => return ← noAllocErr .noAllocCall n fun loc => (s!"{f} (another module's worker; `@[no_alloc]` is not in the interface) is called at {loc}", s!"move {f} into this module")
      | .standard .. | .inline .. | .cffi .. => pure ()
      if ex.name.getRoot == `Nat || ex.name.getRoot == `Int || Target.toNatTagged c.word ex.name then return
    let scalarOnly := s.params.all (fun p => p.erased || !p.ty.isObj) && !s.ret.isObj
    if !scalarOnly then
      noAllocErr .noAllocCall n fun loc => (s!"{f} at {loc} is not known to be allocation-free", "use a primitive known to be allocation-free")

private def copyNote (L : LetCx) (ex : ExtFn) (ys : List Operand) : M Unit := do
  let c ← read
  let n := L.n
  if isCopy ex.name then
    if let some y := ys.head? then
      if tracked c y && !L.after.contains y && ys.countP (·.var == y.var) == 1 then
        if let .uniq _ _ ← valueState y L.busy then
          let msg := s!"{nm c y} is already unique and dead after the `copy` at {site c n}"
          let fix : Diag.Fix := .remove c.d.name.toString none "copy"
          let d : Diag := { id := .copyUnneeded, fn := c.d.name, node := some n, severity := .note, var := some (s!"x_{y}", srcName c y), msg, fix }
          modify fun s => { s with notes := s.notes.push d }

private def primArgs (L : LetCx) (s : OpSig) (rs : List Own) (ys : List Operand) : M (Option St) := do
  let f := s.name
  let c ← read
  let n := L.n
  let R := L.R
  let mut tgt : Option St := none
  for ((y, r), i) in (ys.zip rs).zipIdx do
    if !tracked c y then continue
    let live := L.after.contains y || ys.countP (·.var == y.var) > 1
    let md (j : Nat) : Mode := (s.params[j]?.map (·.mode)).getD {}
    if demands (md i) then
      if (ys.take i).zipIdx.any fun (z, j) => z.var == y.var && demands (md j) then continue
      demand n y (if (md i).unique then [] else (md i).comps) [] (ys.countP (·.var == y.var) > 1) (if R.liveAfter then L.after else {}) L.busy (some (L.k, n + 1)) reason!"parameter {i} of {f} (unique) at {site c n}" (md i).spine
      continue
    match r with
    | .target =>
      if c.nbRoot.contains c.d.name then
        demand n y [] [] (ys.countP (·.var == y.var) > 1) (if R.liveAfter then L.after else {}) L.busy (some (L.k, n + 1)) reason!"the in-place target of {f} at {site c n} (`@[no_alloc]`)"
        tgt := some (.uniq none [])
      else
        let s ← consume n y live L.busy
        noteTgt L.x y s
        tgt := some s
    | .owned => discard <| consume n y live L.busy
    | .retain => retainArg R n y f
    | _ => pure ()
  return tgt

private def primResult (L : LetCx) (f : Lean.Name) (ext : Option ExtFn) (en : Option Entry) (tgt : Option St)
    (ys : List Operand) (rs : List Own) : M St := do
  let c ← read
  let n := L.n
  let x := L.x
  if let some ex := ext then
    match ex.kind with
    | .const .. => return .sh { id := .global, node := n, what := reason!"the constant {f} is shared (read at {site c n})", ref := f }
    | .hpl .. => return modeSt ex.rmode (.sh { id := .call, node := n, what := reason!"{nm c x} is the result of {f} at {site c n}, whose result is not `unique`" })
    | .standard .. | .inline .. | .lean .. | .static .. | .cffi .. => pure ()
  match en with
  | some en => match en.res, tgt with
    | .excl, _ | .fresh, _ => pure (match ext.bind (fun _ => spineCopy? f) with | some (_, r) => uniqSp r | none => .uniq none [])
    | .iff, some (.uniq _ _) | .oob, some (.uniq _ _) => pure (.uniq none [])
    | .iff, some (.sh o) => pure (.sh o)
    | .oob, some (.sh o) =>
      let tgtName := (ys.zip rs).find? (·.2 == .target) |>.map (nm c ·.1) |>.getD "?"
      pure (.sh (org .oobPath n reason!"{nm c x} is the result of {f} at {site c n} on {tgtName}, which is not unique ({o.what}); its out-of-range path returns {tgtName} unchanged"))
    | .elem, _ => pure (.sh { id := .field, node := n, what := reason!"{nm c x} is an element read at {site c n}; the array still holds it" })
    | _, _ => pure (.sh { id := .call, node := n, what := reason!"{nm c x} is the result of {f} at {site c n}" })
  | none => pure (.sh { id := .call, node := n, what := reason!"{nm c x} is the result of {f} at {site c n}, not known to be unique" })

private def extSt (L : LetCx) (s : OpSig) (en : Option Entry) (test : Bool) (ys : List Operand) (ext : Option ExtFn := none) : M St := do
  let rs := rolesWith s.params en
  primAlloc L s en ext
  if let some ex := ext then copyNote L ex ys
  let tgt ← primArgs L s rs ys
  if test then
    if let some y := ys.head? then
      observe .excl L.x (Seen.ofSt (← cur y L.busy))
  primResult L s.name ext en tgt ys rs

private def primSt (L : LetCx) (f : Lean.Name) (ys : List Operand) : M St := do
  let some ex := (← read).ext? f | pure (.sh { id := .call, node := L.n, what := reason!"{f} is unknown" })
  extSt L ⟨f, ex.params, ex.ret⟩ (entry? ex) false ys (some ex)

private def resetSt (L : LetCx) (y : Var) : M St := do
  let c ← read
  observe .res L.x (Seen.ofSt (← cur y L.busy))
  pure (.sh { id := .call, node := L.n, what := reason!"{nm c L.x} is a reset token" })

private def reboxSt (L : LetCx) (old : Option Operand) (computed : St) : M St := do
  if let some o := old then observe .res L.x (Seen.ofSt (← cur o.var L.busy))
  pure computed

private def letExprWith (R : Rules) (n : Nat) (x : Var) (t : Place.TL) (e : Expr) (after : LiveSet) (k : Code) : M Unit := do
  let c ← read
  let L : LetCx := { R, n, x, after, busy := (Expr.vars e).foldl (·.insert ·) after, k }
  let computed (_ : Unit) : St := .sh { id := .call, node := n, what := reason!"{nm c x} is computed at {site c n}" }
  let res : St ← match e with
    | .lit l => litSt L l
    | .var y => L.consume y.var 1
    | .ctor ci size usize ssize fs | .reuse _ ci size usize ssize _ fs => ctorSt L t ci size usize ssize fs
    | .proj (.obj i) y => projSt L true i y
    | .field i y => projSt L false i y
    | .conv cv y =>
      let key := c.keys.getD x .anyTy
      match cv.image? key y.var L.released with
      | some u => match u.ty with
        | .struct _ r => structConvSt L u r y
        | .arr _ | .adt _ => refConvSt L u y
        | .int => aliasConvSt L y u
        | .sum a =>
          unless u.owns && ((← cur y L.busy) matches .uniq ..) do
            if let some adt := c.p.adt? a then
              let policy := ImagePlan.Policy.native c.shaped.get
              let fields := (ImagePlan.ctors c.tags[y.var]? adt).flatMap (policy.members u.slot)
              sharePaths L y (fields.flatMap (ImagePlan.Field.retained policy u.dir))
            else discard <| aliasConvSt L y u
          if u.dir == .box then boxSt L u.ty else pure (computed ())
        | _ => catchall% if u.dir == .box then boxSt L u.ty else pure (computed ())
      | none => match cv.kind key with
        | .retag => L.consume y.var 1
        | .natBox => pure (.uniq none [])
        | .rebox => reboxSt L cv.reuse? (computed ())
        | .box | .unbox | .natSmall | .reshape => pure (computed ())
    | .mk ys => mkSt L ys
    | .op (.arr op el) ys => aopSt L op el ys
    | .pap _ _ _ ys => papSt L ys
    | .ap f ys => apSt L f ys
    | .call g ys => callSt L g ys
    | .prim f ys => primSt L f ys
    | .op o ys => match o.sig? with
      | some s => extSt L s (opEntry? o) (o matches .excl .test) ys (match o with | .clo c@(.call _) => some c.ext | _ => catchall% none)
      | none => pure (computed ())
    | .reset _ y _ => resetSt L y
    | _ => pure (computed ())
  let res := if !R.projShared && (e matches .proj (.obj _) _) then St.uniq none [] else res
  if tracked c x then
    unless c.tagged.contains x do setSt x res
    if c.wantFacts then modify fun s => { s with facts := s.facts.push (factOf c n x res) }


private def loopRank (width : Nat) (m : HashMap Var St) : Nat × Nat × Nat :=
  let weight (sp : Option Spine) (fs : List (Nat × St)) :=
    match sp with
    | none => 1
    | some [] => 2 + (width - fs.length)
    | some r => 2 + r.foldl (fun n (_, is) => n + is.countP (fun i => (fs.lookup i).all (· matches .uniq ..))) 0
  m.fold (init := (0, 0, 0)) fun (roots, fields, facts) _ s => match s with
    | .sh _ => (roots, fields, facts)
    | .uniq sp fs | .pend _ _ sp fs _ =>
      let (fields, facts) := fs.foldl (init := (fields, facts + weight sp fs)) fun (fields, facts) (_, f) =>
        match f with
        | .uniq sc cs => (fields + (nullary sc).toNat, facts + weight sc cs + cs.countP (·.2 matches .uniq ..))
        | .pend .. | .sh _ => (fields, facts)
      (roots + (nullary sp).toNat, fields, facts)

private def loopJoin (n firstJump : Nat) (meet : List (Nat × HashMap Var St) → Option (HashMap Var St))
    (runB : Analysis.Run M Nat (Walk.Jumps St) Unit) (m : HashMap Var St) : M Unit := do
  let rank := loopRank ((← read).inferWidth.getD 0)
  let initial ← get
  let jumps ← getThe (HashMap JoinId (Walk.Jumps St))
  let rec solve (entry : HashMap Var St) : M Unit := do
    set { initial with st := entry }
    MonadStateOf.set jumps
    let (_, back) ← runB (n + 1) none
    let some next := meet ((firstJump, entry) :: (back.getD #[]).toList) | return
    if _h : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (rank next) (rank entry) then
      solve next
  termination_by rank entry
  decreasing_by exact _h
  solve m

private def hooks (R : Rules) : Walk.Hooks Ctx S St where
  letE n x t e after k := letExprWith R n x t e after k
  jpLive n ps body := do
    let c ← read
    return match c.liveAt[n]? with | some l => HashSet.ofList l.toList | none => ps.foldl (fun s (p, _) => s.erase p) (RC.live c.rc c.jlive body)
  jmpArg n x again busy lent := do
    let c ← read
    if let some p := lent then
      if tracked c x then
        return .sh { id := .alias, node := n, what := reason!"{nm c p} borrows {nm c x} at {site c n}", arg := nm c x }
    let s ← consume n x again busy
    return match s with | .sh o => .sh { o with arg := nm c x } | s => s
  alt _ x tag _ run := match tag with
    | some t => withReader (fun c => { c with tags := c.tags.insert x t }) run
    | none => run
  join n p loop lb js runB plain := do
    let c ← read
    let meet := R.meet c (fun x => lb.contains x || p.ps.any (·.1 == x))
    let some m := meet js | pure ()
    if !loop then
      modify fun s => { s with st := m }
      discard <| plain (n + 1) none
    else
      let (firstJump, _) :: _ := js | return
      loopJoin n firstJump meet runB m
  ret n x := do
    let c ← read
    if tracked c x then
      let st ← match ← valueState x {x} with | .uniq sp fs => pure (.uniq sp fs) | _ => pure shUnknown
      modify fun s => { s with rets := s.rets.push st }
    let m := c.d.rmode
    unless demands m do
      discard <| consume n x false {x}
      return
    let why := reason!"the result of {c.d.name} (unique) at {site c n}"
    let d0 := (← get).diags.size
    let cs := if m.unique || !m.fields.isEmpty then [] else m.comps
    demand n x cs m.fields false {} {x} none why m.spine
    if (← get).diags.size > d0 then
      modify fun s => { s with failures := s.failures.push (.result c.d.name) }
  inc n x cnt k := do
    lentUse n x
    let c ← read
    let st := (← get).st
    let moveOut := match k.transferParent? cnt with
      | some y => match st.get? x, st.get? y with
        | some (.pend p _ _ _ _), some (.uniq _ _) => p == y
        | _, _ => false
      | none => false
    if tracked c x && !c.tagged.contains x && !moveOut then
      let o : Origin := { id := .alias, node := n, what := reason!"{nm c x} gets a second reference at {site c n}", arg := nm c x }
      shareField x o
      demote x n
      setSt x (.sh o)
  dec _ x := do
    let c ← read
    if tracked c x then
      observe .dec x (match (← get).st.get? x with
        | some st@(.uniq (some rec) _) => .uniq (if !rec.isEmpty && spineOk rec st then some rec else none)
        | some (.uniq none _) => .uniq none
        | some (.pend ..) | some (.sh _) | none => .shared)

end

def goWith (R : Rules) (n : Nat) (c : Code) : M Unit :=
  indexedWalk (fun i => letI := i; hooks R) n c

abbrev go := goWith {}

def plainHooks (R : Rules) : Walk.Hooks Ctx S St := hooks R

def bignumDiags (narrowed : Program) (f : Lean.Name) (r : Lean.Name := f) (attr : String := "no_alloc") (only : Option (List Var) := none) : List Diag :=
  let copies := narrowed.decls.filter fun d => d.name == f || (only.isNone && (d.made.getLast?.any (·.1 == f)))
  copies.flatMap fun d => (nodes 1 d.body).filterMap fun (n, c) => match c with
    | .let x _ _ (.prim g _) _ => match narrowed.ext? g with
      | some ex =>
        let ce := cName ex
        if (ofNatOp g || Prim.number ce) && (only.all (·.contains x)) then
          let asm := if attr == "no_alloc" then (d.srcs.lookup x).bind (·.assume) else none
          let what := s!"{g} at {d.name}@{n} is a `Nat`/`Int` operation that hpl could not prove small (it may allocate)"
          some { id := if asm.isSome then .noAllocAssumed else .noAllocBignum, severity := if asm.isSome then .note else .error, fn := d.name, node := some n,
                 msg := match asm with | some (l, c) => s!"assumed, not checked: {what} (`assume_no_alloc` at {l}:{c})" | none => what,
                 other := some (s!"{r}@0", s!"{r} is `@[{attr}]`"), fix := .remove r.toString none s!"@[{attr}]",
                 hint := match asm with | some (l, c) => some s!"assume_no_alloc at {(d.srcs.lookup x).map (·.fn) |>.getD .anonymous}:{l}:{c}" | none => some "a fixed-width type, or a bound Narrow derives" }
        else none
      | none => none
    | _ => none

def taggedCtors (body : Code) : VarSet := body.fold (fun tagged node => match node with
  | .let x _ _ (.ctor _ 0 0 0 []) _ => tagged.insert x
  | .let x _ _ (.var y) _ => if tagged.contains y.var then tagged.insert x else tagged
  | .let x t _ (.conv cv y) _ => if cv.kind t.key == .retag && tagged.contains y.var then tagged.insert x else tagged
  | _ => catchall% tagged) {}

private structure Inputs where
  p : Program
  data : Ty.Datas := p.datas
  shaped : Thunk (HashSet Ty.Key) := Ty.leanShaped p.adtMap
  shares : Thunk Ty.Shares := Ty.Shares.of p.adts

private def Inputs.analyseDecl (input : Inputs) (R : Rules) (rets : Retains)
    (capOf : HashMap Lean.Name (Reason × Nat)) (ip : HashMap Lean.Name (List (Option St))) (ir : HashMap Lean.Name (Option St))
    (rt : HashMap Lean.Name Lean.Name) (wantFacts : Bool) (word : Nat) (d : Decl) (inferWidth : Option Nat := none) : Ctx × S :=
  let p := input.p
  let c : Ctx := { toBase := Base.ofDecl p d p.declMap p.extMap, userBorrow := d.pmodes.filterMap fun (x, m) => if m.borrow && !m.unique then some x else none,
                   retains := rets, tagged := taggedCtors d.body, data := input.data, shaped := input.shaped, shares := input.shares,
                   inferWidth, inferP := ip, inferR := ir, nbRoot := rt, wantFacts, word }
  let cap := (capOf[d.name]?).map fun (at_, k) => (d.name, at_, k)
  let infer := ip.getD d.name []
  let init := d.formals.zipIdx.foldl (init := ({} : HashMap Var St)) fun m (p, i) =>
    let (x, t) := p.binder
    if !t.lay.holds then m else
    match cap with
    | some (_, at_, k) => if i < k then m.insert x (.sh (org .captured 0 reason!"{nm c x} is captured by the closure built at {at_}"))
        else m.insert x (.sh (org .param 0 reason!"{nm c x} is a parameter not annotated `unique`"))
    | none =>
      match infer.getD i none with
      | some st => m.insert x st
      | none =>
        let o : St := .sh { id := .param, node := 0, what := reason!"{nm c x} is a parameter of {d.name} not annotated `unique`", ref := .source (c.name? x) }
        m.insert x (modeSt (p.mode.getD {}) o)
  let pf := d.formals.zipIdx.filterMap fun (p, i) =>
    let (x, t) := p.binder
    if !t.lay.holds || !wantFacts then none else
    let f := factOf c 0 x (init.getD x shUnknown) (if (infer.getD i none).isSome then "every call in the program passes it a dead unique value (inferred)"
      else if p.mode.isSome then "declared `unique` (the whole value or its components)" else "")
    some (if p.borrowed || c.userBorrow.contains x then
      { f with kind := "borrowed", origin := none, originNode := 0, why := "borrowed parameter: the caller keeps its reference and this function does not consume it" } else f)
  (c, ((goWith R 1 d.body).exec c { st := init, facts := pf.toArray }).2)

def capsOf (caps : List (Lean.Name × Reason × Nat)) : HashMap Lean.Name (Reason × Nat) :=
  caps.foldl (fun m (g, at_, k) => m.insertIfNew g (at_, k)) {}

def analyse (R : Rules) (p : Program) (rets : Retains) (caps : List (Lean.Name × Reason × Nat)) (ip : HashMap Lean.Name (List (Option St)))
    (ir : HashMap Lean.Name (Option St)) (rt : HashMap Lean.Name Lean.Name := {}) (wantFacts : Bool := true) (word : Nat := 64) : List (Decl × Ctx × S) :=
  let input : Inputs := { p }
  let capOf := capsOf caps
  p.decls.map fun d => let (c, s) := input.analyseDecl R rets capOf ip ir rt wantFacts word d; (d, c, s)

private structure Inference where
  ip : HashMap Lean.Name (List (Option St))
  ir : HashMap Lean.Name (Option St)

private structure Shape where
  fields : HashSet Nat := {0, 1}
  depth : Nat := 3

private def Shape.mode (b : Shape) (m : Mode) : Shape :=
  { fields := m.fields.foldl (·.insert ·) b.fields, depth := max b.depth m.comps.length }

private def Shape.of (p : Program) : Shape :=
  let b := p.exts.foldl (fun (b : Shape) e => b.mode e.rmode) {}
  p.decls.foldl (init := b) fun b d =>
    let b := d.pmodes.foldl (fun b (_, m) => b.mode m) (b.mode d.rmode)
    d.body.fold (fun b node => match node with
      | .let _ _ _ (.proj (.obj i) _) _ | .let _ _ _ (.field i _) _ => { b with fields := b.fields.insert i }
      | .let _ _ _ (.ctor _ _ _ _ fs) _ | .let _ _ _ (.reuse _ _ _ _ _ _ fs) _ =>
        { b with fields := fs.foldl (fun s (slot, _) => match slot with | .obj i => s.insert i | _ => s) b.fields }
      | .let _ _ _ (.mk ys) _ => { b with fields := (List.range ys.length).foldl (·.insert ·) b.fields }
      | .let _ _ _ (.op (.clo c@(.call _)) _) _ => b.mode c.ext.rmode
      | _ => catchall% b) b

private def Shape.topWeight (b : Shape) (depth : Nat) : Nat :=
  let width := b.fields.size
  let node := width + 2 + 2 * width
  match depth with
  | 0 => node + 1
  | k + 1 => node + width * (b.topWeight k + width) + 1

private def Shape.weight (b : Shape) : Nat → St → Nat
  | _, .sh _ | _, .pend .. => 0
  | d, .uniq (some []) fs => b.topWeight d + (b.fields.size - fs.length)
  | d, .uniq sp fs =>
    let own := fs.length + match sp with
      | none => 1
      | some r =>
        let explicit := fs.countP fun (i, _) => r.any (·.2.contains i)
        2 + 2 * (b.fields.size - explicit)
    match d with
    | 0 => own
    | k + 1 => fs.foldl (fun n (_, f) => n + b.weight k f) own

private def Inference.remaining (b : Shape) (s : Inference) : Nat :=
  let add (n : Nat) (o : Option St) := n + (o.map (b.weight b.depth)).getD 0
  s.ip.fold (fun n _ ps => ps.foldl add n) (s.ir.fold (fun n _ o => add n o) 0)

private def refine (o : Option St) (evidence : Array St) : Option St := do
  let old ← o
  guard (!evidence.isEmpty)
  let st@(.uniq ..) := evidence.foldl meetU old | none
  return st

def check (R : Rules) (p0 narrowed : Program) (noinline known : Lean.Name → Bool) (infer : Bool := true) (wantFacts : Bool := true)
    (nbKept : List (Lean.Name × Lean.Name × List Var × List Nat) := []) (word : Nat := 64) : Result := Id.run do
  let (p, derived) := deriveRedArg p0
  let rt := nbRoots p
  let na := nbRoots p (·.noAlloc) rt (coldOf (p.decls.filterMap fun d => if d.cold then some d.name else none))
  let rets := retains p
  let caps : List (Lean.Name × Reason × Nat) := p.decls.flatMap fun d => (nodes 1 d.body).filterMap fun (n, c) => match c with
    | .let _ _ _ (.pap g _ _ xs) _ => if known g then none else some (g, .site d.name n, xs.length)
    | _ => none
  let paps : List Lean.Name := p.decls.flatMap (·.body.closFns)
  let papSet : HashSet Lean.Name := paps.foldl (·.insert ·) {}
  let capSet : HashSet Lean.Name := caps.foldl (·.insert ·.1) {}
  let cand (d : Decl) : Bool := infer && (!known d.name || ((rt.contains d.name || na.contains d.name) && !d.nonblocking && !papSet.contains d.name)) &&
    !capSet.contains d.name && !d.hasModes && d.rmode.isDefault && !d.noAlloc
  let shape := Shape.of p
  let ip0 : HashMap Lean.Name (List (Option St)) := p.decls.foldl (init := {}) fun m d =>
    if cand d then m.insert d.name (d.formals.map fun p => if !p.tl.lay.holds || p.borrowed then none else some top) else m
  let ir0 : HashMap Lean.Name (Option St) := p.decls.foldl (init := {}) fun m d =>
    if cand d then m.insert d.name (if d.ret.lay.holds then some top else none) else m
  let mo := Fresh.madeOf p.decls
  let bb := Fresh.byBase p.decls
  let declSet : HashSet Lean.Name := p.decls.foldl (·.insert ·.name) {}
  let input : Inputs := { p }
  let capOf := capsOf caps
  let step (s : Inference) (rs : List (Decl × S)) (atParam : HashMap (Lean.Name × Nat) (Array St)) : Inference :=
    rs.foldl (init := s) fun acc (d, r) =>
      match s.ip[d.name]? with
      | none => acc
      | some ps =>
        let ps' := ps.zipIdx.map fun (o, i) => refine o (atParam.getD (d.name, i) #[])
        let ret := refine (s.ir.getD d.name none) r.rets
        ⟨acc.ip.insert d.name ps', acc.ir.insert d.name ret⟩
  let walk (s : Inference) (d : Decl) : S :=
    (input.analyseDecl R rets capOf s.ip s.ir rt false word d (some shape.fields.size)).2
  let live (called : HashSet Lean.Name) (d : Decl) : Bool := called.contains d.name || !declSet.contains (redArgOf mo bb d.name)
  let ⟨ip, ir⟩ := Analysis.interproc p.decls walk (·.calls) live step (Inference.remaining shape) ⟨ip0, ir0⟩
  let mut out := []
  let mut notes := []
  let mut facts := []
  let mut inferred := []
  for d in p.decls do
    let (_, s) := input.analyseDecl R rets capOf ip ir rt wantFacts word d
    let ad := annotDiags d noinline (derived.contains d.name)
    out := out ++ ad ++ (s.diags.toList.mergeSort (fun a b => a.node.getD 0 ≤ b.node.getD 0))
    notes := notes ++ s.notes.toList
    facts := facts ++ s.facts.toList
    if ip.contains d.name && (((ip.getD d.name []).any (·.isSome)) || (ir.getD d.name none).isSome) then
      let params := (d.params.zip (ip.getD d.name [])).map fun ((x, _), o) => (x, o.map sig)
      inferred := inferred ++ [({ fn := d.name, params, ret := (ir.getD d.name none).map sig } : Inferred)]
  let mut naBig := []
  for d in narrowed.decls do
    if let some (r, vs, _) := nbKept.lookup d.name then
      if rt.contains r then out := out ++ bignumDiags narrowed d.name r "nonblocking" (some vs)
      else naBig := naBig ++ bignumDiags narrowed d.name r "no_alloc" (some vs)
  return { diags := out, notes, inferred, facts, nb := rt.toList, na := na.toList, naBig }

def uniqUses (p : Program) : Std.HashSet (Lean.Name × Nat) :=
  let exts : Std.HashMap Lean.Name ExtFn := p.extMap
  let gain (rs : Option (List Own)) (en : Option Entry) (i : Nat) : Bool :=
    (rs.bind (·[i]?)).any fun r => r == .target || (r == .owned && en.any fun en => en.res == .excl && !en.roles.contains .target)
  RC.paramUses p id (fun
    | .arg (.prim f) i => (exts[f]?).any fun e => gain (some (roles e)) (entry? e) i
    | .arg (.op (.arr op _)) i => op.writeArg == some i
    | .arg (.op o) i => gain (opRoles o) (opEntry? o) i
    | .token => true
    | _ => false) false true

end Hpl.Unique
