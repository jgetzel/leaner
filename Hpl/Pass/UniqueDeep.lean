module

public import Hpl.Pass.UniqueTypes
public import Hpl.Base.Options
import Hpl.Pass.RCDefs
import Hpl.Front.Fresh
import Hpl.Front.PrimSym
import Hpl.Front.CodeKit
import Std.Data.HashMap.AdditionalOperations
public import Hpl.Front.PrimSym
public import Hpl.Pass.Unique.Walk
import Hpl.Pass.Unique
open Gear

public section

namespace Hpl.Unique.Deep

open Std

def elemSlot : Nat := 1 <<< 20

inductive DSt where
  | deep
  | pend (p : Var) (i : Nat) (idx : Option Var)
  | sh (o : Origin)
  deriving Inhabited

def DSt.isDeep : DSt → Bool
  | .deep => true
  | _ => false

def DSt.origin : DSt → Option Origin
  | .sh o => some o
  | _ => none

def shJoin (n : Nat) : DSt := .sh { id := .join, node := n, what := "the branches that reach this join point disagree" }

def meet (n : Nat) : DSt → DSt → DSt
  | .deep, .deep => .deep
  | .pend p i a, .pend q j b => if p == q && i == j then .pend p i (if a == b then a else none) else shJoin n
  | .sh o, _ | _, .sh o => .sh o
  | _, _ => shJoin n

structure Rules where
  elemShallow : Bool := true
  deriving Hashable

structure Ctx extends Base where
  rets : Retains
  ip : HashMap Lean.Name (List Bool)
  ipWhy : HashMap (Lean.Name × Nat) Origin
  ir : HashMap Lean.Name (Except Origin (List Nat))
  demands : HashMap Lean.Name (List Nat)

instance : Scoped Ctx := ⟨Ctx.toBase, fun f c => { c with toBase := f c.toBase }⟩

structure S extends Walk.S DSt where
  scal : VarSet := {}
  checked : Array Lean.Name := #[]

instance : Holds S DSt := ⟨S.toS, fun f s => { s with toS := f s.toS }⟩

abbrev M := Walk.M Ctx S DSt

def isScal (x : Var) : M Bool := return (← getThe S).scal.contains x

def stOf (x : Var) : M DSt := do
  return ((← getThe S).st.get? x).getD (.sh { id := .call, node := 0, what := "a value the analysis does not track" })

def erase (x : Var) : M Unit := modify fun s => { s with st := s.st.erase x }

def pendOn (p : Var) (i : Option Nat := none) : M (List (Var × Nat × Option Var)) := do
  return (← getThe S).st.toList.filterMap fun (x, s) => match s with
    | .pend q j idx => if q == p && i.all (· == j) then some (x, j, idx) else none
    | _ => none

def slotWhat (c : Ctx) (p : Var) (i : Nat) : Reason :=
  if i == elemSlot then reason!"an element of {nm c p}" else reason!"field {i} of {nm c p}"

def release (n : Nat) (p : Var) (only : Var × Nat × Option Var → Bool := fun _ => true) : M Unit := do
  let c ← read
  let sp ← stOf p
  for (x, i, idx) in (← pendOn p) do
    if !only (x, i, idx) then continue
    match sp with
    | .deep => setSt x .deep
    | .pend q _ _ => setSt x (.sh { id := .field, node := n, what := reason!"{nm c x} is {slotWhat c p i}, which is itself held by {nm c q}" })
    | .sh o => setSt x (.sh { o with what := reason!"{nm c x} is {slotWhat c p i}, and {nm c p} is not deep-unique: {o.what}" })

def sweep (n : Nat) (alive : LiveSet) : M Unit := do
  let dead := (← getThe S).st.toList.filterMap fun (x, _) => if alive.contains x then none else some x
  for p in dead do
    release n p
  for p in dead do
    erase p

def share (x : Var) (o : Origin) : M Unit := do
  setSt x (.sh o)
  for (y, _, _) in (← pendOn x) do setSt y (.sh o)

partial def shareUp (x : Var) (o : Origin) : M Unit := do
  let s ← stOf x
  share x o
  if let .pend p _ _ := s then shareUp p o

def consume (n : Nat) (x : Var) (again : Bool) (busy : LiveSet) : M DSt := do
  let c ← read
  if !tracked c x || (← isScal x) then return .deep
  if again then
    let o : Origin := { id := .alias, node := n, what := reason!"{nm c x} is moved at {site c n} and used again", arg := nm c x }
    shareUp x o
    return .sh o
  let live := (← pendOn x).filter fun (y, _, _) => busy.contains y
  if let (y, i, _) :: _ := live then
    let o : Origin := { id := if i == elemSlot then .elem else .field, node := n,
                        what := reason!"{nm c y}, {slotWhat c x i}, is still live when {nm c x} is moved at {site c n}: the cell is held twice" }
    shareUp x o
    return .sh o
  let s ← stOf x
  erase x
  match s with
  | .deep => return .deep
  | .pend p i _ =>
    let o : Origin := { id := if i == elemSlot then .elem else .field, node := n,
                        what := reason!"{nm c x} is {slotWhat c p i}, which still holds it when it is moved at {site c n}" }
    shareUp p o
    return .sh o
  | .sh o => return .sh o

def retained (n : Nat) (x : Var) (what : Reason) : M Unit := do
  let c ← read
  if !tracked c x || (← isScal x) then return
  shareUp x { id := .retained, node := n, what := reason!"{nm c x} is passed borrowed to {what} at {site c n}, which may keep a reference" }

def readOf (R : Rules) (n : Nat) (y : Var) (i : Nat) (idx : Option Var) (x : Var) (busy : LiveSet) : M DSt := do
  let c ← read
  if !tracked c y then return .sh { id := .call, node := n, what := reason!"{nm c x} is read from a value the analysis does not track" }
  if i == elemSlot && !R.elemShallow then return .deep
  match ← stOf y with
  | .sh o => return .sh { o with what := reason!"{nm c x} is {slotWhat c y i}, and {nm c y} is not deep-unique: {o.what}" }
  | _ =>
    let same := (← pendOn y (some i)).filter fun (z, _, _) => busy.contains z
    if let (z, _, _) :: _ := same then
      let o : Origin := { id := .alias, node := n, what := reason!"{nm c x} and {nm c z} are both {slotWhat c y i}: they may be one cell" }
      setSt z (.sh o)
      return .sh o
    return .pend y i idx

def cOf (e : ExtFn) : String := (Prim.native? e.name).getD (Unique.cName e)

def argRoles (rs : List Unique.Own) (ys : List Var) : List (Var × Unique.Own) :=
  (ys.zip rs).filter (·.2 != .erased)

def busyOf (after : LiveSet) (ys : List Var) : LiveSet := ys.foldl (·.insert ·) after

def primTransfer (R : Rules) (n : Nat) (x : Var) (f : Lean.Name) (arr : Option Prim.Arr) (number : Thunk Bool)
    (roles : List Unique.Own) (ys : List Var) (after : LiveSet) : M DSt := do
  let c ← read
  if ys.isEmpty then return .sh { id := .global, node := n, what := reason!"{nm c x} is the constant {f}, which every use shares" }
  let rs := argRoles roles ys
  let busy := busyOf after ys
  let again (y : Var) := after.contains y || ys.count y > 1
  match arr, rs.map (·.1) with
  | some .get, [a, i] => readOf R n a elemSlot (some i) x busy
  | some .get, [dflt, a, _] =>
    discard <| readOf R n a elemSlot none x busy
    retained n dflt f
    return .sh { id := .global, node := n, what := reason!"{nm c x} may be {f}'s default {nm c dflt}, a value other uses share" }
  | some .set, [a, i, v] =>
    let sv ← consume n v (again v) busy
    let sa ← stOf a
    release n a fun (y, j, idx) => j == elemSlot && idx == some i && after.contains y
    target n x a (again a) busy sv (keepIdx := true) sa
  | some .push, [a, v] =>
    let sv ← consume n v (again v) busy
    target n x a (again a) busy sv (keepIdx := true) (← stOf a)
  | some .perm, a :: _ => target n x a (again a) busy .deep (keepIdx := false) (← stOf a)
  | some .empty, _ => return .deep
  | _, _ =>
    let mut r : DSt := .deep
    for (y, role) in rs do
      match role with
      | .borrow => pure ()
      | .retain => retained n y f
      | _ =>
        let s ← consume n y (again y) busy
        if r.isDeep then if let .sh o := s then r := .sh o
    if number.get then return r
    return .sh { id := .call, node := n, what := reason!"{nm c x} is the result of {f}, which the analysis does not know to be deep-unique" }
where
  target (n : Nat) (x a : Var) (again : Bool) (busy : LiveSet) (sv : DSt) (keepIdx : Bool) (sa : DSt) : M DSt := do
    let c ← read
    if again then
      let o : Origin := { id := .alias, node := n, what := reason!"{nm c a} is updated at {site c n} and used again: the update copies it, and the copy shares its elements", arg := nm c a }
      shareUp a o
      return .sh o
    for (y, j, idx) in ← pendOn a do
      if busy.contains y then setSt y (.pend x j (if keepIdx then idx else none))
    erase a
    match sa, sv with
    | .deep, .deep => return .deep
    | .deep, .sh o => return .sh o
    | .deep, _ => return .sh { id := .call, node := n, what := reason!"a value stored into {nm c x} at {site c n} is not deep-unique" }
    | .pend p i _, _ =>
      let o : Origin := { id := if i == elemSlot then .elem else .field, node := n, what := reason!"{nm c a} is {slotWhat c p i}, which still holds it: the update copies it" }
      shareUp p o
      return .sh o
    | .sh o, _ => return .sh o

def prim (R : Rules) (n : Nat) (x : Var) (f : Lean.Name) (ys : List Var) (after : LiveSet) : M DSt := do
  let c ← read
  let some e := c.extOf[f]? | return .sh { id := .call, node := n, what := reason!"{nm c x} is the result of {f}" }
  let cn := cOf e
  primTransfer R n x f (Prim.arrKind? cn) (Prim.number cn) (Unique.roles e) ys after

def noCell (keys : HashMap Var Ty.Lean) (x : Var) : Expr → Bool
  | .lit (.nat v) => v < 2 ^ 63
  | .lit .erased => true
  | .ctor _ 0 0 0 _ => true
  | .conv cv _ => match cv.kind (keys.getD x .anyTy) with
    | .natBox => true
    | .box => match cv.held with
      | .bool | .u8 | .u16 => true
      | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .struct .. | .arr .. | .adt .. | .sum .. | .u128 => false
    | .unbox | .rebox | .natSmall | .retag | .reshape => false
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .ctor .. | .var .. | .call .. | .prim .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false

def aliasState (n : Nat) (x y : Var) (after : LiveSet) : M DSt := do
  let c ← read
  if !tracked c y then pure .deep
  else if (← isScal y) then do
    modify fun s => { s with scal := s.scal.insert x }
    pure .deep
  else if after.contains y then do
    let o := org .alias n reason!"{nm c x} and {nm c y} are one value, both live after {site c n}"
    share y o
    pure (.sh o)
  else do
    for (z, j, idx) in ← pendOn y do setSt z (.pend x j idx)
    let s ← stOf y
    erase y
    pure s

def letExpr (R : Rules) (n : Nat) (x : Var) (e : Expr) (after : LiveSet) : M Unit := do
  let c ← read
  let again (y : Var) (ys : List Var) := after.contains y || ys.count y > 1
  let st : DSt ← match e with
    | .lit (.nat v) => pure (if v < 2 ^ 63 then .deep else .sh (org .global n reason!"{nm c x} is a big number literal, a constant every use shares"))
    | .lit .erased => pure .deep
    | .lit (.str _) => pure (.sh (org .global n reason!"{nm c x} is a string literal: a static object with count 0, which every use shares"))
    | .lit _ => pure (.sh (org .global n reason!"{nm c x} is a static object with count 0"))
    | .var y => aliasState n x y after
    | .proj (.obj i) y => readOf R n y i none x (after.insert y)
    | .proj _ _ => pure .deep
    | .conv cv y => match cv.mode with
      | .copy => if cv.layKind == .retag then aliasState n x y after else pure .deep
      | .reuse _ => unmodeled n x e
    | .arith .. | .natCmp .. | .wide .. => pure .deep
    | .ctor _ _ _ _ fs => do
      let ys := fs.filterMap fun (s, y) => match s with | .obj _ => some y.var | _ => none
      let busy := busyOf after ys
      let mut r : DSt := .deep
      for y in ys do
        let s ← consume n y (again y ys) busy
        if r.isDeep then
          r := match s with
            | .deep => .deep
            | .sh o => .sh { o with what := reason!"{nm c x} holds {nm c y}: {o.what}" }
            | _ => .sh (org .field n reason!"{nm c x} holds {nm c y}, which is not deep-unique")
      pure r
    | .call g ys => callExpr n x g (ys.map (·.var)) after
    | .prim f ys => prim R n x f (ys.map (·.var)) after
    | .pap g _ _ ys => do
      let ys := ys.map (·.var)
      let busy := busyOf after ys
      for y in ys do discard <| consume n y (again y ys) busy
      pure (.sh (org .closure n reason!"{nm c x} is a closure of {g}"))
    | .ap f ys => do
      let f := f.var
      let ys := ys.map (·.var)
      let busy := busyOf after (f :: ys)
      for y in f :: ys do discard <| consume n y (again y (f :: ys)) busy
      pure (.sh (org .call n reason!"{nm c x} is the result of a closure call"))
    | .op o ys => match o.sig? with
      | some s => primTransfer R n x s.name o.arr? false (rolesWith s.params (opEntry? o)) (ys.map (·.var)) after
      | none => unmodeled n x e
    | _ => unmodeled n x e
  if noCell c.keys x e then modify fun s => { s with scal := s.scal.insert x }
  if tracked c x then setSt x st
where
  unmodeled (n : Nat) (x : Var) (e : Expr) : M DSt := do
    let c ← read
    for y in Expr.vars e do if tracked c y then share y (org .call n reason!"{nm c y} is used by an expression the analysis does not model")
    pure (.sh (org .call n reason!"{nm c x} is computed by an expression the analysis does not model"))
  callExpr (n : Nat) (x : Var) (g : Lean.Name) (ys : List Var) (after : LiveSet) : M DSt := do
    let c ← read
    if ys.isEmpty then return .sh (org .global n reason!"{nm c x} is the constant {g}, which every use shares")
    let dem := c.demands.getD g []
    let some gd := c.declOf[g]? | do
      for i in dem do refuse n x g (ys[i]?.getD x) i none (org .call n reason!"{g} is not a function of the program")
      return .sh (org .call n reason!"{nm c x} is the result of {g}")
    if !dem.isEmpty then modify fun st => { st with checked := st.checked.push g }
    for i in dem do
      if i >= ys.length || i >= gd.formals.length then refuse n x g (ys[i]?.getD x) i (some gd) (org .call n reason!"{g} is called with {ys.length} arguments, the join's own value is at {i}")
    let busy := busyOf after ys
    let mut argSt : HashMap Nat DSt := {}
    for (y, i) in ys.zipIdx do
      let some q := gd.formals[i]? | continue
      if !tracked c y then continue
      if q.borrowed then
        if (c.rets.getD g []).getD i true then retained n y reason!"parameter {i} of {g}"
        if dem.contains i then refuse n x g y i (some gd) (org .param n reason!"{nm c y} is passed to {g}'s borrowed parameter {i}: the caller keeps its reference")
        continue
      let s ← consume n y (after.contains y || ys.count y > 1) busy
      argSt := argSt.insert i s
      if c.ip.contains g then modify fun st => { st with calls := st.calls.push (g, i, s) }
      if dem.contains i then
        if let .sh o := s then refuse n x g y i (some gd) o
    match c.ir.getD g (.error (org .call n reason!"the result of {g} is not known")) with
    | .ok cs =>
      match cs.findSome? fun i => match argSt.getD i .deep with | .sh o => some o | .deep => none | _ => some (org .call n "") with
      | none => return .deep
      | some o => return .sh { o with node := n, what := reason!"{nm c x} is the result of {g}, deep-unique only if its argument is: {o.what}" }
    | .error o => return .sh { o with node := n, what := reason!"{nm c x} is the result of {g}: {o.what}" }
  refuse (n : Nat) (_x : Var) (_g : Lean.Name) (y : Var) (i : Nat) (gd : Option Decl) (o : Origin) : M Unit := do
    let c ← read
    let arity := match gd with | some d => d.formals.length | none => i + 1
    let w := if i + 1 == arity then "b" else "a"
    let what := toString o.what
    let other := if o.node == 0 then none else some (s!"{c.d.name}@{o.node}", what)
    modify fun st => { st with diags := st.diags.push {
      id := .parJoinDeep, fn := c.d.name, node := some n, var := some (s!"x_{y}", none),
      msg := s!"x_{y}, the join's `{w}`, is not deep-unique here (its value exclusive and every cell below it reachable only through it): the jobs' count operations could touch a cell another value holds; note: {(Unique.sharedId o).text}: {what}",
      other, fix := .remove c.d.name.toString none "LeanerPar.join",
      hint := some "build each job's value in this function or a compiler-made one, from fresh cells, and use nothing below it afterwards" } }

def hooks (R : Rules) : Walk.Hooks Ctx S DSt where
  letE n x _ e after _ := do
    letExpr R n x e after
    sweep n after
  jpLive _ ps body := do
    let c ← read
    return ps.foldl (fun s pa => s.erase pa.1) (RC.live c.rc c.jlive body)
  jmpArg n x again busy _ := consume n x again busy
  alt n _ _ a run := do
    let c ← read
    sweep n (TreeSet.ofList (RC.live c.rc c.jlive a).toList)
    run
  join n p _ lb js _ runB := do
    match js with
    | [] => pure ()
    | (_, m) :: rest =>
      let c ← read
      let keys := lb.toList ++ p.ps.map (·.1)
      let met := keys.foldl (fun acc x =>
        let s := rest.foldl (fun s (_, m') => meet n s ((m'.get? x).getD (shJoin n))) ((m.get? x).getD (shJoin n))
        if tracked c x then acc.insert x s else acc) ({} : HashMap Var DSt)
      modify fun s => { s with st := met }
      discard <| runB (n + 1) none
  ret n x := do
    let c ← read
    if tracked c x then
      let s ← consume n x false {}
      modify fun st => { st with rets := st.rets.push s }
  inc _ _ _ _ := pure ()
  dec _ _ := pure ()

abbrev RFact := Except Origin (List Nat)

def walkDecl (R : Rules) (p : Program) (idx : HashMap Lean.Name Decl × HashMap Lean.Name ExtFn) (rets : Retains) (cand : Decl → Bool)
    (ip : HashMap Lean.Name (List Bool)) (ipWhy : HashMap (Lean.Name × Nat) Origin) (ir : HashMap Lean.Name RFact)
    (demands : HashMap Lean.Name (List Nat)) (d : Decl) (over : Option (Nat → DSt) := none) : S :=
  let c : Ctx := { toBase := Base.ofDecl p d idx.1 idx.2, rets, ip, ipWhy, ir, demands }
  let inf := ip.getD d.name []
  let init := d.formals.zipIdx.foldl (init := ({} : HashMap Var DSt)) fun m (q, i) =>
    let (x, t) := q.binder
    if !t.lay.holds then m else
    if q.borrowed then m.insert x (.sh (org .param 0 reason!"{nm c x} is a borrowed parameter of {d.name}: its caller keeps a reference"))
    else if let some f := over then m.insert x (f i)
    else if inf.getD i false then m.insert x .deep
    else if cand d then m.insert x (.sh ((ipWhy.get? (d.name, i)).getD (org .param 0 reason!"{nm c x} is a parameter of {d.name}, and no call in the program gives it a deep-unique value")))
    else m.insert x (.sh (org .param 0 reason!"{nm c x} is a parameter of {d.name}, which Lean's code may call with a shared value"))
  let run : M Unit := do
    sweep 0 (TreeSet.ofList (RC.live c.rc {} d.body).toList)
    Walk.run (hooks R) 1 d.body
  (run.exec c { st := init }).2

def resultOf (d : Decl) (s : S) : Option Origin :=
  if s.rets.isEmpty then some (org .call 0 reason!"{d.name} returns nothing") else
  s.rets.toList.findSome? fun r => match r with
    | .deep => none
    | .sh o => some o
    | _ => some (org .field 0 "a returned value is a field of a value still held")

def summary (walk : Option (Nat → DSt) → S) (d : Decl) : RFact :=
  let owned := d.formals.zipIdx.filterMap fun (p, i) => if p.tl.lay.holds && !p.borrowed then some i else none
  let shp (i : Nat) : DSt := .sh (org .param 0 reason!"parameter {i} of {d.name} is not deep-unique at the call")
  match resultOf d (walk (some fun _ => .deep)) with
  | some o => .error o
  | none =>
    let cs := owned.filter fun j => (resultOf d (walk (some fun i => if i == j then shp i else .deep))).isSome
    if (resultOf d (walk (some fun i => if cs.contains i then .deep else shp i))).isNone then .ok cs else .ok owned

private structure Inference where
  ip : HashMap Lean.Name (List Bool)
  ir : HashMap Lean.Name RFact
  why : HashMap (Lean.Name × Nat) Origin := {}

private def Inference.remaining (decls : List Decl) (s : Inference) : Nat :=
  decls.foldl (init := 0) fun n d =>
    let n := n + (s.ip.getD d.name []).count true
    match s.ir.get? d.name with
    | some (.ok cs) => n + (d.formals.length - cs.length) + 1
    | _ => n

def check (R : Rules) (p : Program) (known : Lean.Name → Bool) (demands : List (Lean.Name × List Nat)) : List Diag := Id.run do
  if demands.isEmpty then return []
  let dem : HashMap Lean.Name (List Nat) := demands.foldl (fun m (s, is) => m.insert s is) {}
  let rets := Unique.retains p
  let idx := Unique.Ctx.index p
  let paps : HashSet Lean.Name := p.decls.foldl (fun s d => d.body.closFns.foldl (·.insert ·) s) {}
  let cand (d : Decl) : Bool := !known d.name && !paps.contains d.name && !d.hasModes && d.rmode.isDefault
  let ip0 : HashMap Lean.Name (List Bool) := p.decls.foldl (init := {}) fun m d =>
    if cand d then m.insert d.name (d.formals.map fun p => p.tl.lay.holds && !p.borrowed) else m
  let ir0 : HashMap Lean.Name RFact := p.decls.foldl (init := {}) fun m d => if d.ret.lay.holds then m.insert d.name (.ok []) else m
  let mo := Fresh.madeOf p.decls
  let bb := Fresh.byBase p.decls
  let declSet : HashSet Lean.Name := p.decls.foldl (·.insert ·.name) {}
  let step (s : Inference) (_ : List (Decl × S)) (atParam : HashMap (Lean.Name × Nat) (Array DSt)) : Inference :=
    p.decls.foldl (init := s) fun acc d =>
      let acc := match s.ip.get? d.name with
        | some ps =>
          let ps' := ps.zipIdx.map fun (b, i) => b && (atParam.get? (d.name, i)).any (fun sts => sts.all DSt.isDeep)
          let why := ps.zipIdx.foldl (init := acc.why) fun why (b, i) =>
            if !b then why else
            match (atParam.getD (d.name, i) #[]).toList.reverse.findSome? DSt.origin with
            | some o => why.insert (d.name, i) o
            | none => why
          { acc with ip := acc.ip.insert d.name ps', why }
        | none => acc
      match s.ir.get? d.name with
      | some (.ok required) =>
        let fact : RFact := match summary (walkDecl R p idx rets cand s.ip s.why s.ir {} d ·) d with
          | .ok cs => .ok ((List.range d.formals.length).filter fun i => required.contains i || cs.contains i)
          | .error o => .error o
        { acc with ir := acc.ir.insert d.name fact }
      | _ => acc
  let walk (s : Inference) (d : Decl) : S :=
    walkDecl R p idx rets cand s.ip s.why s.ir {} d
  let live (called : HashSet Lean.Name) (f : Decl) : Bool := !(cand f && !called.contains f.name && declSet.contains (redArgOf mo bb f.name))
  let ⟨ip, ir, ipWhy⟩ := Analysis.interproc p.decls walk (·.calls) live step (Inference.remaining p.decls) ⟨ip0, ir0, {}⟩
  let rs := p.decls.map fun d => walkDecl R p idx rets cand ip ipWhy ir dem d
  let checked := rs.foldl (fun a s => a ++ s.checked) #[]
  let seen (g : Lean.Name) : Bool := checked.contains g || p.decls.any fun d => checked.contains d.name && d.made.any (·.1 == g)
  let unchecked : List Diag := demands.filterMap fun (g, _) => if seen g then none else some {
    id := .parJoinDeep, fn := g, var := none,
    msg := s!"{g}, a join of values with object fields, is called where the deep-unique check does not see its arguments (not a direct call of the program)",
    other := none, fix := .remove g.toString none "LeanerPar.join", hint := none }
  return rs.flatMap (fun s => s.diags.toList) ++ unchecked

def Rules.of (t : Options.TestOpts) : Rules :=
  match t.mutantUnique with
  | some .elem => { elemShallow := false }
  | some .liveness | some .borrow | some .proj | some .join | some .ensure | none => {}

def _root_.Hpl.Unique.Rules.of (t : Options.TestOpts) : Unique.Rules :=
  match t.mutantUnique with
  | some .liveness => { liveAfter := false }
  | some .borrow => { retains := false }
  | some .proj => { projShared := false }
  | some .join => { joinCut := false }
  | some .ensure => { ensures := false }
  | some .elem | none => {}

end Hpl.Unique.Deep
