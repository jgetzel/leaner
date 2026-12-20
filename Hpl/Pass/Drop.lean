module

import Hpl.Front.CodeKit
public import Hpl.Pass.ParCheck
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Pass.RCTab
public import Hpl.Front.IRUtil
public import Hpl.Pass.PassTypes
public import Gear.Dedup
open Gear

public section

namespace Hpl.Drop
open Std

def budget : Nat := 64

def spineOf (drops : Drops) (i : Ty.Lean) : List (Nat × List Nat) :=
  match drops[i]? with
  | some t => t.ctors.filterMap fun c => if c.objs.isEmpty then none else
      some (c.cidx, (c.objs.zipIdx.filter fun (f, _) => f == .ty i).map (·.2))
  | none => []

abbrev Canon := List (Ty.Lean × List (Nat × Nat × List (Option Nat)))

def canon (drops : Drops) (i : Ty.Lean) : Canon := Id.run do
  let mut order : Array Ty.Lean := #[i]
  let mut index : HashMap Ty.Lean Nat := ({} : HashMap Ty.Lean Nat).insert i 0
  let mut out : Array (Ty.Lean × List (Nat × Nat × List (Option Nat))) := #[]
  for k in [0:drops.size + 1] do
    let some j := order[k]? | break
    let some t := drops[j]? | continue
    let mut cs : Array (Nat × Nat × List (Option Nat)) := #[]
    for c in t.ctors do
      let mut fs : Array (Option Nat) := #[]
      for f in c.objs do
        match f with
        | .any => fs := fs.push none
        | .ty m =>
          let n := index.getD m order.size
          if n == order.size then
            order := order.push m
            index := index.insert m n
          fs := fs.push (some n)
      cs := cs.push (c.cidx, c.bytes, fs.toList)
    out := out.push (t.key, cs.toList)
  return out.toList

structure St where
  used : HashSet Lean.Name
  fns : HashMap (Ty.Lean × Bool) Lean.Name := {}
  byCanon : HashMap (Canon × Bool) Lean.Name := {}
  nextJ : Nat := 0
  todo : List (Ty.Lean × Bool) := []
  log : Array String := #[]
  moveOutFns : Array Lean.Name := #[]

abbrev M := StateT St (Except String)

private def dropAt (drops : Drops) (i : Ty.Lean) : M DropTy := do
  let some t := drops[i]? | throw s!"leaner: drop: missing type {i.render}"
  return t

private def fieldKey (drops : Drops) (D : Ty.Datas) (owner : Ty.Lean) (tag j : Nat)
    (f : DropField) : M Ty.Lean := do
  let slot := D.keyAt owner (some tag) (.obj j)
  match f with
  | .ty child =>
    let t ← dropAt drops child
    let some k := slot | return t.key
    let some merged := t.key.mergeEvidence? k
      | throw s!"leaner: drop: object slot {j} of constructor {tag} of {owner} has type {k}, expected {t.key}"
    return merged
  | .any =>
    let some k := slot | throw s!"leaner: drop: missing object slot {j} of constructor {tag} of {owner}"
    return k

def takeFields (drops : Drops) (D : Ty.Datas) (owner : Ty.Lean) (tag : Nat) (x : Var)
    (ys : List (DropField × Nat × Var)) (ib : Nat) (b : Code) : M Code :=
  ys.foldrM (init := b) fun (f, j, y) body => do
    let k ← fieldKey drops D owner tag j f
    return .let (ib + j) .usize false (.lit (.int .usize j))
      (.let y (.stated k .obj) false (.op (.drop .get) [Operand.of x, Operand.of (ib + j)]) body)

def fnOf (drops : Drops) (k : Ty.Lean × Bool) : M Lean.Name := do
  if let some f := (← get).fns[k]? then return f
  let t ← dropAt drops k.1
  let h := (canon drops k.1, k.2)
  if let some f := (← get).byCanon[h]? then
    modify fun s => { s with fns := s.fns.insert k f }
    return f
  let f := Fresh.pick (← get).used ((Made.drop (hash h.1) h.2).name .anonymous)
  modify fun s => { s with used := s.used.insert f, fns := s.fns.insert k f, byCanon := s.byCanon.insert h f, todo := k :: s.todo,
                           log := s.log.push s!"drop-fn\t{f}\t{t.key.render}\t{if k.2 then "spine" else "counted"}" }
  return f

private instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }

def guarded (t : DropOp) (g : Lean.Name) (x : Var) (d : Var) (k : Code) (n : Nat) : M (Code × Nat) := do
  let j ← freshJ
  let (e, r) := (n, n + 1)
  return (.jp j [] {} k (.let e (.bool) false (.op (.drop t) [Operand.of x]) (.cases (Operand.of e) [(0, .dec x (.jmp j [])), (1, .let r (.u8) false (.call g [Operand.of x, Operand.of d]) (.jmp j []))] none)), n + 2)

def testOf (sp : Bool) : DropOp := if sp then .owned else .excl

def mkFn (drops : Drops) (D : Ty.Datas) (pool : Bool) (i : Ty.Lean) (sp : Bool) (name : Lean.Name) : M Decl := do
  let (x, d) := (0, 1)
  let t ← dropAt drops i
  let params : List (Var × Place.TL) := [(x, .stated t.key .obj), (d, .usize)]
  let spine := spineOf drops i
  let mut next := 2
  let mut alts : List (Nat × Code) := []
  for c in t.ctors do
    let fs := c.objs.zipIdx.map fun (f, j) => (f, j, next + j)
    let ib := next + c.objs.length
    next := next + 2 * c.objs.length
    let typed := fs.filter fun (f, _, _) => f != .any
    let onSpine (j : Nat) : Bool := sp && ((spine.lookup c.cidx).getD []).contains j
    let tail := (typed.filter fun (_, j, _) => onSpine j).getLast? <|> typed.getLast?
    let (z, e, z1) := (next, next + 1, next + 2)
    next := next + 3
    let mut rest : Code := .let z (.u8) false (.lit (.int .u8 0)) (.ret (Operand.of z))
    if let some (DropField.ty k, j, y) := tail then
      let u := k == i && onSpine j
      let g ← fnOf drops (k, u)
      rest := .let e (.bool) false (.op (.drop (testOf u)) [Operand.of y])
        (.cases (Operand.of e) [(0, .dec y (.let z (.u8) false (.lit (.int .u8 0)) (.ret (Operand.of z)))), (1, .let z1 (.u8) false (.call g [Operand.of y, Operand.of d]) (.ret (Operand.of z1)))] none)
    for (f, j, y) in fs.reverse do
      if tail.any (·.2.1 == j) then continue
      match f with
      | .any => rest := .dec y rest
      | .ty k =>
        let u := k == i && onSpine j
        let g ← fnOf drops (k, u)
        let (jv, ok, lim, one, d1, r, e) := (next, next + 1, next + 2, next + 3, next + 4, next + 5, next + 6)
        next := next + 7
        rest := .jp jv [] {} rest
          (.let lim (.usize) false (.lit (.int .usize budget)) (.let ok (.bool) false (.arith .lt (Operand.of d) (Operand.of lim))
            (.cases (Operand.of ok) [(0, .dec y (.jmp jv [])),
                        (1, .let e (.bool) false (.op (.drop (testOf u)) [Operand.of y])
                              (.cases (Operand.of e) [(0, .dec y (.jmp jv [])),
                                         (1, .let one (.usize) false (.lit (.int .usize 1)) (.let d1 (.usize) false (.arith .add (Operand.of d) (Operand.of one))
                                               (.let r (.u8) false (.call g [Operand.of y, Operand.of d1]) (.jmp jv []))))] none))] none)))
    let (szv, u) := (next, next + 1)
    next := next + 2
    let b := .let szv (.usize) false (.lit (.int .usize c.bytes)) (.let u (.u8) false (.op (.drop (.free pool)) [Operand.of x, Operand.of szv]) rest)
    alts := alts ++ [(c.cidx, ← takeFields drops D t.key c.cidx x fs ib b)]
  let cells : Code := match alts with
    | [(_, b)] => b
    | _ => .cases (Operand.of x) alts none
  return { name, made := [(.anonymous, .drop (hash (canon drops i)) sp)], formals := params.map Decl.Param.plain, ret := .u8, body := cells, internal := true }

structure Cx where
  drops : Drops
  D : Ty.Datas
  fn : Lean.Name
  pool : Bool
  tys : HashMap Var Place.TL
  of : HashMap Var Ty.Lean
  releases : Decl.Releases
  shapes : List (Var × ShapeFact)
  known : HashMap Var Nat := {}
  pj : HashMap Var (Var × Nat) := {}
  scal : HashSet Var := {}

def inlineCell (cx : Cx) (owner : Ty.Lean) (i : Ty.Lean) (u : Bool) (c : DropCtor) (x z : Var) (k : Code) (n : Nat) : M (Code × Nat) := do
  let spine := ((spineOf cx.drops i).lookup c.cidx).getD []
  let ys := c.objs.zipIdx.map fun (f, j) => (f, j, n + j)
  let ib := n + c.objs.length
  let mut n := n + 2 * c.objs.length
  let (szv, w) := (n, n + 1)
  n := n + 2
  let mut rest := k
  for (f, j, y) in ys.reverse do
    match f with
    | .any => rest := .dec y rest
    | .ty kt =>
      let uk := kt == i && u && spine.contains j
      let (r, n') ← guarded (testOf uk) (← fnOf cx.drops (kt, uk)) y z rest n
      rest := r; n := n'
  let b := .let szv (.usize) false (.lit (.int .usize c.bytes)) (.let w (.u8) false (.op (.drop (.free cx.pool)) [Operand.of x, Operand.of szv]) rest)
  return (← takeFields cx.drops cx.D owner c.cidx x ys ib b, n)

def projs (m : HashMap Var (Var × Nat)) (c : Code) : HashMap Var (Var × Nat) := Code.walk (fun m _ fc => match fc with
  | .let x _ _ (.proj (.obj j) y) k => k (m.insert x (y.var, j))
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k m
  | .jp _ _ _ b k => k (b m)
  | .cases _ alts d => alts.foldl (fun m pa => pa.2 m) ((d.map (· m)).getD m)
  | .jmp .. | .ret _ | .unreachable => m) m c

private def context? (drops : Drops) (D : Ty.Datas) (pool : Bool) (d : Decl) (move : Bool) : Option Cx := do
  let of := typesOf d
  guard (!of.isEmpty)
  return { drops, D, fn := d.name, pool, tys := d.tlMap, of, releases := d.releases, shapes := d.shapes,
           pj := if move then projs {} d.body else {} }

private def Cx.arm (cx : Cx) (x : Var) (tag : Nat) : Cx :=
  if !cx.tys[x]?.any (·.lay == .obj) then cx else
  let cx := if cx.shapes.any (fun e => e.1 == x && match e.2 with | .ctor c objs _ _ => c == tag && objs > 0 | _ => false)
    then { cx with known := cx.known.insert x tag } else cx
  if scalar cx.drops cx.of x tag then { cx with scal := cx.scal.insert x } else cx

private def Cx.release? (cx : Cx) (x : Var) : Option (Ty.Lean × Bool) := do
  let i ← cx.of[x]?
  return (i, (cx.releases.spine? x).any (· == spineOf cx.drops i))

private structure Window where
  cell : Var
  moved : List Var
  ty : Ty.Lean
  plan : DropWin

private def window (c : Code) : Option (List Var × Var) :=
  Code.walk (fun is _ fc => match fc with
  | .inc a 1 k => k (a :: is)
  | .let _ _ _ (.proj ..) k => k is
  | .dec x _ => if is.isEmpty then none else some (is.reverse, x)
  | _ => catchall% none) [] c

private def moveOut? (cx : Cx) (c : Code) : Option Window := do
  guard (!cx.pj.isEmpty)
  let (is, x) ← window c
  unless cx.tys[x]?.any (·.lay == .obj) do none
  let tg ← cx.known[x]?
  let (i, spine) ← cx.release? x
  let ct ← (cx.drops[i]?).bind fun t => t.ctors.find? (·.cidx == tg)
  let slots ← is.mapM fun a => match cx.pj[a]? with
    | some (y, j) => if y == x && j < ct.objs.length then some j else none
    | none => none
  unless (dedup slots).length == slots.length && (dedup is).length == is.length do none
  return { cell := x, moved := is, ty := i,
           plan := { slots, moved := is.length, objs := ct.objs.length, bytes := ct.bytes, spine, pool := cx.pool } }

def rw (cx : Cx) (next : Nat) (c : Code) : M (Code × Nat) := Code.walk (fun (cx, next, win) node fc => match fc with
  | .let x t cst e k => do let (k, n) ← k (cx, next, win); return (.let x t cst e k, n)
  | .jp j ps jc b k => do
    let (b, n) ← b (cx, next, false)
    let (k, n) ← k (cx, n, false)
    return (.jp j ps jc b k, n)
  | .cases x alts dflt => do
    let mut n := next
    let mut as := []
    for ta in alts do
      let tg := ta.1
      let cx' := cx.arm x.var tg
      let (a', n') ← ta.2 (cx', n, false)
      as := as ++ [(tg, a')]; n := n'
    match dflt with
    | some a => let (a', n') ← a (cx, n, false); return (.cases x as (some a'), n')
    | none => return (.cases x as none, n)
  | .inc a m k => do
    if win then let (k, n) ← k (cx, next, true); return (.inc a m k, n)
    match moveOut? cx node with
    | some w =>
      modify fun s => if s.moveOutFns.back? == some cx.fn then s else { s with moveOutFns := s.moveOutFns.push cx.fn }
      let rec_ := s!"moveout\t{cx.fn}\tx_{w.cell}\t{w.ty.render}\tslots={",".intercalate (w.plan.slots.map toString)}{if w.plan.spine then "\tspine" else ""}"
      unless (← get).log.contains rec_ do modify fun s => { s with log := s.log.push rec_ }
      let (k, n) ← k (cx, next, true)
      return (.inc a m k, n)
    | none => let (k, n) ← k (cx, next, false); return (.inc a m k, n)
  | .dec x k => do
    let (k, n) ← k (cx, next, false)
    if win then return (.dec x k, n)
    if cx.scal.contains x then return (.dec x k, n)
    match cx.tys[x]?, cx.release? x with
    | some { lay := .obj, key, .. }, some (i, u) =>
      let t ← dropAt cx.drops i
      let cell := match cx.known[x]? with
        | some tg => t.ctors.find? (·.cidx == tg)
        | none => none
      let rec_ := s!"drop\t{cx.fn}\tx_{x}\t{t.key.render}\t{if u then "spine" else "counted"}{if cell.isSome then "\tinline" else ""}"
      unless (← get).log.contains rec_ do modify fun s => { s with log := s.log.push rec_ }
      let z := n
      match cell with
      | some c =>
        let j ← freshJ
        let e := n + 1
        let (b, n') ← inlineCell cx (t.key.refineRead (some key)) i u c x z (.jmp j []) (n + 2)
        return (.let z (.usize) false (.lit (.int .usize 0)) (.jp j [] {} k (.let e (.bool) false (.op (.drop (testOf u)) [Operand.of x])
          (.cases (Operand.of e) [(0, .dec x (.jmp j [])), (1, b)] none))), n')
      | none =>
        let (c, n') ← guarded (testOf u) (← fnOf cx.drops (i, u)) x z k (n + 1)
        return (.let z (.usize) false (.lit (.int .usize 0)) c, n')
    | _, _ => return (.dec x k, n)
  | .jmp .. | .ret _ | .unreachable => return (node, next)) (cx, next, false) c

def program (p : Program) (skip : Decl → Bool := fun _ => false) (pool : Bool := true) :
    Except String (Program × Array String × Array Lean.Name) := do
  if p.drops.isEmpty then return (p, #[], #[])
  let D := p.datas
  let drops := dropsOf p
  let go : M (List Decl) := do
    let mut ds := []
    for d in p.decls do
      if skip d then ds := ds ++ [d]; continue
      let some cx := context? drops D pool d true | ds := ds ++ [d]; continue
      modify fun s => { s with nextJ := d.firstJoin }
      let (b, _) ← rw cx (Decl.firstVar d) d.body
      ds := ds ++ [{ d with body := b }]
    let mut made := []
    for _ in [0:4 * p.drops.length + 4] do
      let some k := (← get).todo.head? | break
      modify fun s => { s with todo := s.todo.tail }
      let some f := (← get).fns[k]? | continue
      made := made ++ [← mkFn drops D pool k.1 k.2 f]
    return ds ++ made
  let (decls, s) ← go.run { used := Fresh.used p }
  if s.fns.isEmpty && s.log.isEmpty then return (p, #[], #[])
  return (p.withDecls decls, s.log, s.moveOutFns)

private def lowerCode (cx : Cx) (n : Nat) (c : Code) : Code × Nat :=
  Code.walk (fun (cx, n, pend) node fc => match fc with
  | .inc a m k =>
    match pend with
    | some _ => k (cx, n, pend)
    | none =>
      match moveOut? cx node with
      | some w => k (cx, n, some (.op (.drop (.moveout w.plan)) (Operand.of w.cell :: w.moved.map Operand.of)))
      | none => let (k, n) := k (cx, n, none); (.inc a m k, n)
  | .let x t cst e k => let (k, n) := k (cx, n, pend); (.let x t cst e k, n)
  | .dec x k =>
    match pend with
    | some e => let (k, n') := k (cx, n + 1, none); (.let n (.u8) false e k, n')
    | none => let (k, n) := k (cx, n, none); (if cx.scal.contains x then k else .dec x k, n)
  | .jp j ps jc b k => let (b, n) := b (cx, n, none); let (k, n) := k (cx, n, none); (.jp j ps jc b k, n)
  | .cases x alts d =>
    let (as, n) := alts.foldl (fun (as, n) ta =>
      let (a, n) := ta.2 (cx.arm x.var ta.1, n, none); (as ++ [(ta.1, a)], n)) ([], n)
    match d with
    | some a => let (a, n) := a (cx, n, none); (.cases x as (some a), n)
    | none => (.cases x as none, n)
  | .jmp .. | .ret _ | .unreachable => (node, n)) (cx, n, (none : Option Expr)) c

def lower (p : Program) (moveOutFns : Array Lean.Name) (pool : Bool := true) : Program := Id.run do
  if p.drops.isEmpty then return p
  let drops := dropsOf p
  let D := p.datas
  let move := HashSet.ofList moveOutFns.toList
  return p.mapDecls fun d =>
    match context? drops D pool d (move.contains d.name) with
    | some cx => { d with body := (lowerCode cx d.firstVar d.body).1 }
    | none => d

structure LowerIn where
  jobs : List (Lean.Name × Made)
  parDiags : List Diag
  deep : List Diag
  moveOutFns : Array Lean.Name

end Hpl.Drop

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def drop : Pass Unit (Array Lean.Name) phF phC :=
  let ks : List Knob := [.drop, .pool]
  withJpContracts {
    name := "drop"
    Params := Gates × List String
    params c _ := (gates ks c, c.defer)
    finish := .snapS
    run := fun (g, defer) _ prog => do
      let (prog, dlog, moveOutFns) ← if g.off .drop then pure (prog, #[], #[]) else
        ofExcept (Drop.program prog (fun d => defer.any d.deferredBy) (pool := !g.off .pool))
      return (.out (← logged (prog, dlog)), moveOutFns) }

def dropLower : Pass Drop.LowerIn Unit phC phC :=
  let ks : List Knob := [.par, .pool]
  withJpContracts {
    name := "drop-lower"
    Params := Gates
    params c _ := gates ks c
    run := fun g i prog => do
      let (pdiags, plog) := if g.off .par then ([], #[]) else ParCheck.check prog i.jobs
      let pdiags := i.parDiags ++ i.deep ++ pdiags
      emit "par" plog
      unless pdiags.isEmpty do
        throw (.diags pdiags none s!"leaner: {pdiags.length} parallel-loop error(s); nothing written")
      return (.out (Drop.lower prog i.moveOutFns (pool := !g.off .pool)), ()) }

end Hpl.Pipeline.Passes
