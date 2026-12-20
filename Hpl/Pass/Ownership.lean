module

import Hpl.Pass.RCLifetime
public import Hpl.Front.Analysis
import Std.Data.TreeMap.AdditionalOperations
public import Gear.Dedup
public import Hpl.Pass.RcCheckSpec
import Hpl.Front.PrimSym
import Hpl.Pass.Operands
import Hpl.Pass.RCTab
import Hpl.Front.DeclEq
open Gear (dedup)

public section

namespace Hpl.Ownership

open RcCheck

def v (x : Var) : String := s!"x_{x}"

def vi (x : Var) : M VI := do
  match (← get).vars[x]? with
  | some i => return i
  | none => throw s!"{v x} is not bound"

def tracked (cx : Cx) (i : VI) : Bool := !(i.src == .imm) && !(lv cx i.ty).isEmpty

def slotsOf (i : VI) : M Slots := do
  return ((← get).toks.getD i.root [(i.path, 0)]).filter (i.path.isPrefixOf ·.1)

def alive (cx : Cx) : Nat → Var → M Bool
  | 0, _ => return false
  | n + 1, x => do
    let i ← vi x
    if !tracked cx i then return true
    match i.src with
    | .imm | .call => return true
    | src =>
      if (← slotsOf i).all (·.2 > 0) then return true
      match src with
      | .lent ls => ls.allM (alive cx n)
      | _ => return false

def live (cx : Cx) (x : Var) : M Bool := do
  alive cx (← get).vars.size x

def anchors (cx : Cx) (keep : Var → VI → Option Var) (gave : List ((Var × List Nat) × Var)) : Nat → Var → M (Option (List Var))
  | 0, _ => return none
  | n + 1, x => do
    let i ← vi x
    if !tracked cx i then return some []
    match i.src with
    | .imm | .call => return some []
    | src =>
      if let some a := keep x i then
        if (← slotsOf i).all (·.2 > 0) then return some [a]
      match src with
      | .lent ls => do
        let viaLenders ← ls.foldlM (init := some []) fun acc l => do
          match acc, ← anchors cx keep gave n l with
          | some a, some b => return some (a ++ b)
          | _, _ => return none
        match viaLenders with
        | some as => return some as
        | none => return (gave.find? fun g => g.1.1 == i.root && g.1.2.isPrefixOf i.path).map fun g => [g.2]
      | _ => return (gave.find? fun g => g.1.1 == i.root && g.1.2.isPrefixOf i.path).map fun g => [g.2]

def setSlots (r : Var) (s : Slots) : M Unit := modify fun st => { st with toks := st.toks.insert r s }

def debit (cx : Cx) (x : Var) : M Unit := do
  let i ← vi x
  if !tracked cx i then return
  let all := (← get).toks.getD i.root [(i.path, 0)]
  setSlots i.root (all.map fun (p, n) => if i.path.isPrefixOf p then (p, n - 1) else (p, n))

def give (cx : Cx) (x : Var) (k : Nat) : M Unit := do
  let i ← vi x
  if !tracked cx i then return
  let all := (← get).toks.getD i.root []
  setSlots i.root (all.map fun (p, n) => if i.path.isPrefixOf p then (p, n + k) else (p, n))

def bind (cx : Cx) (x : Var) (ty : Ty) (src : JpSrc) (n : Nat := if src == .own then 1 else 0) : M Unit := do
  let i : VI := { ty, root := x, path := [], src }
  modify fun st => { st with vars := st.vars.insert x i }
  if tracked cx i then setSlots x ((lv cx ty).map (·, n))

def alias (x : Var) (ty : Ty) (y : Var) (path : List Nat) : M Unit := do
  let i ← vi y
  modify fun st => { st with vars := st.vars.insert x { ty, root := i.root, path := i.path ++ path, src := i.src } }

def small (x : Var) : M Unit := do
  let i ← vi x
  modify fun st => { st with
    vars := st.vars.map fun _ j => if j.root == i.root && j.path == i.path then { j with src := .imm } else j
    toks := if i.path.isEmpty then st.toks.erase i.root else
      st.toks.modify i.root (·.filter fun (p, _) => !i.path.isPrefixOf p) }

private def isImm (x : Var) : M Bool := return (← vi x).src == .imm

def ubOf (x : Var) : M (Option Nat) := return (← vi x).nat?

def sumUb : Option Nat → Option Nat → Option Nat
  | some u, some w => some (u + w)
  | _, _ => none

def primBound {m : Type → Type} [Monad m] (bits : Nat) (bound : Var → m (Option Nat)) (f : Lean.Name) (ys : List Var) : m (Option Nat) :=
  match Prim.op? f, ys with
  | some (.str .length), [_] => pure (some (2 ^ (bits - 3)))
  | some (.num .nat .add), [a, b] => do return sumUb (← bound a) (← bound b)
  | some (.num .nat .sub), [a, _] => bound a
  | _, _ => pure none

def below (x : Var) (op : ArithOp) (a b : Var) : M Unit := do
  unless op matches .lt | .le do return
  let record (tag : Nat) (strict : Bool) (y z : Var) : M Unit := do
    let some n ← ubOf z | return
    if strict && n == 0 then return
    let bound := if strict then n - 1 else n
    modify fun st => { st with below := st.below.insert (x, tag) (y, bound) }
  record 1 (op == .lt) a b
  record 0 (op == .le) b a

def setUb (x : Var) : Option Nat → M Unit
  | none => pure ()
  | some n => do
    let n := ((← ubOf x).map (min n)).getD n
    modify fun st => { st with vars := st.vars.modify x ({ · with nat? := some n }) }
    if n < 2 ^ 63 then small x

structure Uses where
  read : String → Var → M Unit
  take : String → Var → M Unit

def operands (cx : Cx) (uses : Uses) (what : String) (e : Expr) : M Unit := do
  let us := e.operands
  for (y, r) in us do
    match r with
    | .moved _ => give cx y 1
    | .sub .. => pure ()
    | r => if r.owned? cx.masks == some true then uses.take what y
  for (y, r) in us do
    match r with
    | .moved _ | .sub .. => pure ()
    | r => if r.owned? cx.masks != some true then uses.read what y

private def bindValue (cx : Cx) (x : Var) (ty : Ty) (src : JpSrc) : M Unit := do
  bind cx x ty (if (← get).persistent.contains x then .imm else src)

def expr (cx : Cx) (uses : Uses) (x : Var) (ty : Ty) (e : Expr) : M Unit := do
  let what := s!"let {v x}"
  operands cx uses what e
  match e with
  | .lit l => do
    bindValue cx x ty <| match l with
      | .nat n => if n < 2 ^ 63 then .imm else .own
      | .str _ => .own
      | .bool _ | .int .. | .f64 _ | .f32 _ | .erased | .boxed .. | .static _ => .imm
    match l with
    | .nat n | .int _ n => modify fun st => { st with vars := st.vars.modify x ({ · with nat? := some n }) }
    | .bool _ | .f64 _ | .f32 _ | .erased | .str _ | .boxed .. | .static _ => pure ()
  | .var y => do
    bindValue cx x ty (if ← isImm y then .imm else .own)
    setUb x (← ubOf y)
  | .call .. => bindValue cx x ty .own
  | .prim f ys => do
      let ys := ys.map (·.var)
      match RC.borrowedGets.find? (·.2.1 == f) with
      | some (_, g, i) =>
        let ls := (ys[i]?).toList ++ (if g == `Array.get!InternalBorrowed then (ys[1]?).toList else [])
        bindValue cx x ty (.lent ls)
      | none =>
        let small ← match cx.iops[f]?, ys with
          | some c, [a] => if Prim.intOp? c matches some .ofNat | some .negSucc then pure ((← vi a).nat?.any (· < 2 ^ 62)) else pure false
          | _, _ => pure false
        bindValue cx x ty (if cx.consts.contains f then .call else if sizePrims.contains f || small then .imm else .own)
        setUb x (← primBound 64 ubOf f ys)
  | .ctor _ size usize ssize fs => bindValue cx x ty (if size == 0 && usize == 0 && ssize == 0 && fs.isEmpty then .imm else .own)
  | .proj _ y => bindValue cx x ty (.lent [y])
  | .conv c y =>
    match c.kind (cx.keys.getD x .anyTy) with
    | .box | .unbox | .rebox | .retag | .reshape => bindValue cx x ty .own
    | .natSmall => do
      small y; bindValue cx x ty .imm
      match c.held with
      | .f64 | .f32 => pure ()
      | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .obj | .int | .struct .. | .arr .. | .adt .. | .sum .. | .u128 => setUb x (← ubOf y)
    | .natBox => do
      bindValue cx x ty .imm
      let n := (← vi y).nat?
      modify fun st => { st with vars := st.vars.modify x ({ · with nat? := n }) }
  | .natCmp op a b r => do
    small (if r then b else a); bindValue cx x ty .imm
    below x op a b
  | .wide .. => bindValue cx x ty .imm
  | .arith op a b => do
    bindValue cx x ty .imm
    match op with
    | .add => setUb x (sumUb (← ubOf a) (← ubOf b))
    | .sub | .subx => setUb x (← ubOf a)
    | .lt | .le => if (← vi a).ty == .usize && (← vi b).ty == .usize then below x op a b
    | _ => pure ()
  | .pap .. | .ap .. => bindValue cx x ty .own
  | .mk ys | .vmk _ ys => do
    let imm ← (ys.map (·.var)).allM fun y => do let i ← vi y; return i.src == .imm || (lv cx i.ty).isEmpty
    bindValue cx x ty (if imm then .imm else .own)
  | .field i y => do alias x ty y [i]; uses.read s!"{what} := field {i} {v y}" x
  | .vfield c i y => do alias x ty y [c, i]; uses.read s!"{what} := vfield {c} {i} {v y}" x
  | .op (.arr op _) ys => do
    let ys := ys.map (·.var)
    bindValue cx x ty <| match op, ys with
      | .ugetBor, a :: _ | .getBor, a :: _ => .lent [a]
      | .getBor!, d :: a :: _ => .lent [a, d]
      | .size, _ | .small _, _ | .usize, _ => .imm
      | _, _ => .own
  | .op (.clo o) ys => bindValue cx x ty (match o with | .get _ => .lent (ys.map (·.var)) | .keep | .test .. => .imm | .call _ => .own)
  | .op (.late _) _ | .op (.fuse _) _ | .op (.lb _) _ | .op (.drop _) _ | .op (.cat _) _ | .op (.excl _) _ | .reset .. | .reuse .. => bindValue cx x ty .own

def keeps (frees : List (Var × Var × List Nat)) (a : Var) : Bool := frees.any fun e => e.1 == a || e.2.1 == a

private def lender (frees : List (Var × Var × List Nat)) (x : Var) (i : VI) : Option Var := Id.run do
  let mut best : Option (Var × List Nat) := none
  for (a, root, path) in frees do
    if a == x then return some x
    if root == i.root && path.isPrefixOf i.path then
      if let some (b, q) := best then
        if path.length < q.length || (path == q && b < a) then continue
      best := some (a, path)
  return best.map (·.1) <|> if keeps frees i.root then some i.root else none

def tokMap (l : List (Var × Slots)) : Std.TreeMap Var Slots := l.foldl (fun m (r, s) => m.insert r s) {}

def lostWhy (cx : Cx) (keep : Var → Bool) (what : String) (y p : Var) : M String := do
  return match ← anchors cx (fun x _ => some x) [] (← get).vars.size y with
    | some as => s!"{what} passes {v y} to parameter {v p} lent by {v ((as.find? (!keep ·)).getD p)}, which the join point body does not keep"
    | none => s!"{what} passes {v y} to parameter {v p} after its last reference"

def argSrc (cx : Cx) (what : String) (frees : List (Var × Var × List Nat)) (gave : List ((Var × List Nat) × Var))
    (p y : Var) (pl : Option (Var × List Nat)) (c : Nat) : M (Option JpSrc) := do
  if pl.isNone then return none
  let others := gave.filter (·.2 != p)
  let lenders ← anchors cx (lender frees) others (← get).vars.size y
  let kept? := lenders.bind fun as =>
    if as.all (fun a => keeps frees a || others.any (·.2 == a)) then some (dedup (as.mergeSort (· ≤ ·))) else none
  match kept?, c with
  | some [], _ => return some .call
  | some as, _ => return some (.lent as)
  | none, 0 => throw (← lostWhy cx (keeps frees) what y p)
  | none, _ => return some .own

def jumpFacts (cx : Cx) (uses : Uses) (what : String) (info : JInfo) (ys : List Var) : M (Jump × (Var → List Nat → Bool)) := do
  if info.params.length != ys.length then throw s!"{what}: {ys.length} arguments for {info.params.length} parameters" else
  if info.ct.params.length != ys.length then throw s!"{what}: the join point declares no reference counts for its parameters" else
  ys.forM (uses.read what)
  let st ← get
  let frees : List (Var × Var × List Nat) :=
    info.free.fold (fun l x => match st.vars[x]? with | some i => (x, i.root, i.path) :: l | none => l) []
  let places := frees.map (·.2)
  let kept (r : Var) (p : List Nat) : Bool := places.any fun (r', q) => r == r' && (q.isPrefixOf p || p.isPrefixOf q)
  let argPlaces ← ys.mapM fun y => do
    let i ← vi y
    return if tracked cx i then some (i.root, i.path) else none
  let counts := info.ct.counts
  (((ys.zip argPlaces).zip counts).flatMap fun q => if q.1.2.isSome then List.replicate q.2 q.1.1 else []).forM (uses.take what)
  let gave : List ((Var × List Nat) × Var) :=
    ((info.params.zip argPlaces).zip counts).filterMap fun q => if q.2 > 0 then q.1.2.map (·, q.1.1.1) else none
  let srcs ← (((info.params.zip ys).zip argPlaces).zip counts).mapM fun q => argSrc cx what frees gave q.1.1.1.1 q.1.1.2 q.1.2 q.2
  let smalls ← (info.free.toList.mergeSort (· ≤ ·)).filterM fun x => return (← get).vars[x]?.any (·.src == .imm)
  let toks := (← get).toks
  let free := (dedup ((places.map (·.1)).mergeSort (· ≤ ·))).filterMap fun r => toks[r]?.map (r, ·)
  return ({ srcs, smalls, free }, kept)

def startToks (cx : Cx) (v0 : Std.TreeMap Var VI) (free : Std.HashSet Var) (t : Std.TreeMap Var Slots) :
    Std.TreeMap Var Slots :=
  let roots : Std.HashSet Var := Std.HashSet.ofList (free.toList.filterMap fun y => v0[y]?.map (·.root))
  v0.toList.foldl (init := t) fun acc q =>
    if tracked cx q.2 && q.2.root == q.1 && !(roots.contains q.1 && t.contains q.1) then acc.insert q.1 ((lv cx q.2.ty).map (·, 0)) else acc

def freeToks (ct : JpContract) : Std.TreeMap Var Slots := tokMap ct.free

def enter (cx : Cx) (v0 : Std.TreeMap Var VI) (b0 : Bounds) (free : Std.HashSet Var)
    (ps : List (Var × Place.TL)) (ct : JpContract) : M Unit := do
  modify fun st => { st with vars := v0, toks := startToks cx v0 free (freeToks ct), below := b0 }
  ct.smalls.forM small
  (ps.zip ct.params).forM fun q => bind cx q.1.1 q.1.2 q.2.2 q.2.1

def selectCtor (cx : Cx) (x : Var) (t : Nat) : M Unit := do
  let i ← vi x
  if i.ty == .obj && Drop.scalar cx.drops cx.dropTypes x t then return ← small x
  unless i.ty matches .sum _ do return
  if !tracked cx i then return
  let n := i.path.length
  let all := (← get).toks.getD i.root []
  setSlots i.root (all.filter fun (p, _) => !(i.path.isPrefixOf p && (p[n]?.any (· != t))))

def jpFreeOf (st : St) (ps : List (Var × Place.TL)) (body : Code) : Std.HashSet Var :=
  let (r, b, js) := readsBinds body
  let bound : Std.HashSet Var := (b ++ ps.map (·.1)).foldl (·.insert ·) {}
  let outer : List Var := js.flatMap fun j' => ((st.jps[j']?).map (·.free.toList)).getD []
  (r ++ outer).foldl (fun s x => if bound.contains x then s else s.insert x) {}

def jpRestore (j : JoinId) (s0 s : St) : St :=
  { s with jps := match s0.jps[j]? with | some i => s.jps.insert j i | none => s.jps.erase j }

def cases {J β : Type} (cx : Cx) (uses : Uses) (x : Operand) (alts : List (Nat × Code × (Unit → Analysis.T M J β))) (d : Option (Code × (Unit → Analysis.T M J β))) :
    Analysis.T M J (List (Nat × β) × Option β) := do
  uses.read s!"cases {v x}" x
  let s ← getThe St
  let (v0, t0, b0) := (s.vars, s.toks, s.below)
  let refine (t : Nat) : M Unit := do
    if let some (a, n) := b0[(x.var, t)]? then
      if ← live cx a then setUb a (some n)
  let alts' ← alts.mapM fun (t, _, go) => do
    modifyThe St fun st => { st with vars := v0, toks := t0, below := b0 }
    selectCtor cx x t
    refine t
    return (t, ← go ())
  let d' ← d.mapM fun (_, go) => do
    modifyThe St fun st => { st with vars := v0, toks := t0, below := b0 }
    match alts.map (·.1) with
    | [0] => refine 1
    | [1] => refine 0
    | _ => pure ()
    go ()
  return (alts', d')

def site (st : St) (p : Analysis.Jp) : JInfo := { params := p.ps, free := jpFreeOf st p.ps p.body, ct := p.ct }

def seeds (cx : Cx) (ps : List Decl.Param) : M Unit := do
  for p in ps do
    if let some b := p.bound then
      let i ← vi p.x
      if i.path.isEmpty && (lv cx i.ty).all (·.isEmpty) then
        if ← live cx p.x then setUb p.x (some b)

def hasReuse (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => (e matches .reset .. | .reuse ..)
  | _ => false

section
set_option linter.unusedSimpArgs false

attribute [irreducible] hasReuse

end

def unreuse (T : List Var) (c : Code) : Code := Code.walkP (fun T _ fc => match fc with
  | .let x t ct e (_, k) => match e with
    | .reset _ y mv => mv.foldr (fun (_, z) c => .inc z 1 c) (.dec y (k (x :: T)))
    | .reuse w cidx s u ss _ fs => .let x t ct (.ctor cidx s u ss fs) (k (T.erase w))
    | e@(.lit ..) | e@(.var ..) | e@(.call ..) | e@(.prim ..) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk ..) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.op ..) | e@(.wide ..) => .let x t ct e (k T)
  | .jp j ps jc (b, fb) (_, fk) => .jp j ps jc (fb (T.filter (readsBinds b).1.contains)) (fk T)
  | .cases x alts d => .cases x (alts.map fun p => (p.1, p.2.2 T)) (d.map (·.2 T))
  | .inc x n (_, k) => .inc x n (k T)
  | .dec x (_, k) => if T.contains x then k (T.erase x) else .dec x (k T)
  | .jmp j ys => .jmp j ys
  | .ret x => .ret x
  | .unreachable => .unreachable) T c

def counted (d : Decl) : Decl := if hasReuse d.body then { d with body := unreuse [] d.body } else d

def cxOf (p : Program) (frozenWord : Option Nat := none) : Cx where
  drops := Drop.dropsOf p
  frozen := frozenWord.map fun word => (word, RC.oncesOf p)
  masks := RC.masksOf p
  consts := RC.constsOf p
  adts := p.adtMap
  iops := RC.iopsOf p
  rets := p.exts.foldl (init := {}) fun m e => m.insert e.name e.ret

def sameContext (a b : Cx) : Bool :=
  a.drops == b.drops && a.frozen == b.frozen && a.masks == b.masks && a.consts == b.consts && a.iops == b.iops && a.rets == b.rets &&
  a.adts.size == b.adts.size && a.adts.all fun k t => b.adts[k]?.any (·.vals == t.vals)

def sameInput (a b : Decl) : Bool :=
  let tl (t u : Place.TL) := t.lay == u.lay && t.key == u.key && t.facts.object.bind (·.dropKey) == u.facts.object.bind (·.dropKey)
  a.formals.length == b.formals.length &&
  (a.formals.zip b.formals).all (fun (p, q) => p.x == q.x && p.borrowed == q.borrowed && p.bound == q.bound && tl p.tl q.tl) &&
  Code.beqWith (· == ·) tl a.body b.body

def run {J β : Type} (walk : Cx → Analysis (Analysis.T M J) Unit J β) (cx : Cx) (d : Decl) : Except String β :=
  let cx := { cx with keys := d.keyMap, dropTypes := Drop.typesOf d }
  let go : M β := do
    for p in d.formals do bind cx p.x p.tl (if p.borrowed then .call else .own)
    seeds cx d.formals
    (walk cx).eval () d.body
  let persistent := match cx.frozen with
    | none => {}
    | some (word, onces) => RC.frozenIn cx.consts onces word d
  go.run' { persistent }

end Hpl.Ownership
