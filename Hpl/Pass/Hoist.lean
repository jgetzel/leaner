module

import Hpl.Front.CodeKit
import Hpl.Front.Layout.Of
import Hpl.Front.PrimSym
import Hpl.Pass.Facts
import Hpl.Pass.Imply
import Hpl.Spec.Fuse
public import Hpl.Pass.Linkage
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Front.IRUtil
public import Hpl.Pass.VersionBase
import Gear.Dedup
public import Hpl.Front.Codec
public import Hpl.Front.Par
public import Hpl.Pass.Unique.Facts
public import Hpl.Pass.Unique.Modes
import Hpl.Front.IRKey
import Hpl.Pass.Layout
import Hpl.Pass.Unique
open Gear

public section

namespace Hpl.Hoist

open Std (HashMap HashSet)

def fastBase? (mo : Fresh.MadeMap) (f : Lean.Name) : Option Lean.Name := Fresh.asOf mo f .fast

def isSlowOf (mo : Fresh.MadeMap) (b g : Lean.Name) : Bool := Fresh.asOf mo g .slow == some b

def uOps : List (Lean.Name × Nat × Lean.Name) :=
  Prim.table (· matches .arr _ .get | .arr _ .set) fun r => match r.op with
    | .arr c o => do pure (r.name, ← r.arg? .idx, ← Prim.nameOf? (.arr c (if o == .get then .uget else .uset)))
    | _ => none

def writes : List (Lean.Name × Nat × ExclW) :=
  Prim.table (fun | .arr c o => (o matches .set | .uset) || (c == .arr && o matches .swap) | _ => false) fun r => match r.op with
    | .arr c o => do pure (r.name, ← r.arg? .arr, .arr c o)
    | _ => none

def writeIdx? (g : Lean.Name) : Option Nat := (writes.find? (·.1 == g)).map (·.2.1)

def exclIdx? : ExclOp → Option Nat
  | .write w => some w.arrIdx
  | .uswap => some 0
  | .test | .ensure _ | .take .. | .spare _ => none

def pushIdx? : Lean.Name → Option Nat := pushArg?

def chainIdx? (g : Lean.Name) : Option Nat := writeIdx? g <|> pushIdx? g

def hasInc (x : Var) (c : Code) : Bool := c.any fun
  | .inc y _ _ => y == x
  | _ => false

def aopWrite : AOp → Bool
  | .set! | .set | .uset | .swap | .swapIfInBounds | .push => true
  | _ => false

def chainWrite? : Expr → Option Var
  | .prim g xs => ((chainIdx? g).bind (xs[·]?)).map (·.var)
  | .op (.arr op _) xs => if aopWrite op then (op.target? xs).map (·.var) else none
  | .op (.excl o) xs => ((exclIdx? o).bind (xs[·]?)).map (·.var)
  | _ => catchall% none

def guardedWrites (body : Code) (chain spare : HashSet Var) (prior : Decl.Writes := {}) : Decl.Writes :=
  body.fold (fun acc c => match c with
    | .let x _ _ e _ => match chainWrite? e with
      | some y => if chain.contains y then acc.add x e y (.guarded (spare.contains y)) else acc
      | none => acc
    | _ => acc) prior

def introduced : List Lean.Name := uOps.map (·.2.2) ++ writes.map (·.1)

def mapLets (rw : Var → Place.TL → Expr → Option (List (Var × Place.TL × Expr))) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e _ k => match rw x t e with
      | some ls => ls.foldr (fun q k => .let q.1 q.2.1 (q.1 == x && ct) q.2.2 k) k
      | none => .let x t ct e k
    cases := fun _ x alts d => .cases x alts d }) () c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] mapLets

end

def slowJp? (mo : Fresh.MadeMap) (base : Lean.Name) : Code → Option JoinId
  | .jp j [] _ (.let _ _ _ (.call g _) (.ret _)) _ => if isSlowOf mo base g then some j else none
  | _ => none

def mapFastCall (fast : Lean.Name) (wrap : List Operand → Operand → Place.TL → Bool → Code) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e c k => match e, c with
      | .call g xs, .let _ _ _ _ (.ret r') => if g == fast && x == r'.var then wrap xs r' t ct else c
      | _, _ => .let x t ct e k }) () c

def guardedCaller (mo : Fresh.MadeMap) (f g : Lean.Name) : Bool :=
  g == f || some g == fastBase? mo f

def onlyDispatchedBy (mo : Fresh.MadeMap) (callers : HashMap Lean.Name (List Lean.Name)) (f : Lean.Name) : Bool :=
  (callers.getD f []).all (guardedCaller mo f)

def callerMap (p : Program) : HashMap Lean.Name (List Lean.Name) :=
  p.decls.foldl (init := {}) fun m d => d.body.calls.foldl (fun m (g, _) => m.insert g (d.name :: m.getD g [])) m

def simpOther (boxed : HashMap Var Var) (w : Var) (o : Operand) : List (Var × Place.TL × Expr) × Operand :=
  match boxed[o.var]? with
  | some u => ([], { o with var := u })
  | none => ([(w, .natWord .usize, .natSmall .usize o)], { o with var := w })

def simpPrim (uswap : Bool) (boxed : HashMap Var Var) (g : Lean.Name) (xs : List Operand) : Option Expr :=
  let boxedAt (r : Prim.Role) : Option Operand := (Prim.arg? g r).bind (xs[·]?) |>.bind fun a => (boxed[a.var]?).map ({ a with var := · })
  if uswap && Prim.op? g == some (.arr .arr .swap) then match boxedAt .idx, boxedAt .idx2 with
    | some u, some w => ((Prim.arg? g .arr).bind (xs[·]?)).map fun arr => .op (.excl .uswap) [arr, u, w]
    | _, _ => none
  else match uOps.find? (·.1 == g) with
  | some (_, i, ug) => (xs[i]?.bind fun a => (boxed[a.var]?).map ({ a with var := · })).map fun u => .prim ug (xs.set i u)
  | none => none

def uAop : AOp → Option AOp
  | .get => some .uget
  | .getBor => some .ugetBor
  | .set => some .uset
  | _ => none

def simpLet (uswap : Bool) (ok : Ty → Expr → Bool) (boxed extra : HashMap Var Var) (x : Var) (t : Place.TL) : Expr → Option (List (Var × Place.TL × Expr))
  | .conv c y => if c.kind t.key == .natSmall && (c.held matches .usize) then (boxed[y.var]?).map fun u => [(x, t, .var { y with var := u })] else none
  | .natCmp op y z sr =>
    if !Layout.cmp op then none else
    match boxed[y.var]?, boxed[z.var]?, extra[x]? with
    | some uy, _, some w => if sr || boxed.contains z.var then some ((simpOther boxed w z).1 ++ [(x, t, .arith op { y with var := uy } (simpOther boxed w z).2)]) else none
    | none, some uz, some w => if !sr then some ((simpOther boxed w y).1 ++ [(x, t, .arith op (simpOther boxed w y).2 { z with var := uz })]) else none
    | _, _, _ => none
  | .op (.arr op e) xs =>
    match xs with
    | a :: i :: rest =>
      match uAop op, boxed[i.var]? with
      | some o, some u => some [(x, t, .op (.arr o e) (a :: { i with var := u } :: rest))]
      | _, _ => none
    | _ => none
  | .prim g xs =>
    match simpPrim uswap boxed g xs with
    | some e' => if ok t e' then some [(x, t, e')] else none
    | none => none
  | _ => catchall% none

def natBoxes (keys : HashMap Var Ty.Lean) (ds : HashMap Var Expr) : HashMap Var Var :=
  ds.fold (init := {}) fun m x e => match e with
    | .conv c u => if c.kind (keys.getD x .anyTy) == .natBox then m.insert x u else m
    | _ => catchall% m

def simpExtra (boxed : HashMap Var Var) (ds : List (Var × Expr)) (n : Nat) : HashMap Var Var × Nat :=
  ds.foldl (fun s q => match q.2 with
    | .natCmp _ y z _ => if boxed.contains y || boxed.contains z then (s.1.insert q.1 s.2, s.2 + 1) else s
    | _ => s) ({}, n)

def simp (d : Decl) (uswap := true) (ok : Ty → Expr → Bool := fun _ _ => true) : Decl :=
  let ds := Version.lets {} d.body
  let keys := d.keyMap
  let natBox (x : Var) (c : Conv) (_ : Operand) : Bool := c.kind (keys.getD x .anyTy) == .natBox
  let boxed : HashMap Var Var := natBoxes keys ds
  let extra := (simpExtra boxed ds.toList d.firstVar).1
  let body := mapLets (simpLet uswap ok boxed extra) d.body
  let reads : HashSet Var := HashSet.ofList (Layout.readsC body)
  let types := Thunk.mk fun _ => d.tlMap
  let writes := (d.writes.keep fun x w => ds[x]?.any w.matchesExpr).mapExpr fun x e =>
    match types.get[x]?.bind (fun t => simpLet uswap ok boxed extra x t e) with
    | some [(_, _, rhs)] => rhs
    | _ => e
  { d with writes, body := Code.dropLets (fun x e => (match e with | .conv c u => natBox x c u | _ => catchall% false) && !reads.contains x) body }

private structure Store where
  op : PrimOp
  elem : Ty
  src : Operand
  idx : Operand

private def store? (exts : HashMap Lean.Name ExtFn) (adts : HashMap Ty.Key AdtInfo) : Expr → Option Store
  | .op (.arr op el) [a, i, _] => do
    guard ((op matches .set | .uset) && !el.holdsRef adts)
    return ⟨.arr .arr op, el, a, i⟩
  | .prim f [a, i, _, _] => do
    let ext ← exts[f]?
    let .arr c op ← ext.standardOp? | none
    guard (c != .arr && (op matches .set | .uset))
    let [arr, idx, val, proof] := ext.params | none
    guard (!arr.erased && !idx.erased && !val.erased && val.ty.isScalar && proof.erased)
    return ⟨.arr c op, val.ty, a, i⟩
  | _ => catchall% none

private structure Stores where
  pending : HashMap Var Store := {}
  overwritten : Array (Var × Operand) := #[]

private def betweenStores (ix : PassCache.Facts.Index) : Expr → Bool
  | .prim f _ =>
    (ix.find? f).any fun fact => fact.noEffect && fact.total
  | e => catchall% Fuse.totalExpr {} e

private def stores (write : Expr → Option Store) (ix : PassCache.Facts.Index) (ty : Operand → Option Place.LTy)
    (s : Stores) : Code → Stores
  | .let x t ct e _ =>
    match write e with
    | some w =>
      let overwritten := match s.pending[w.src.var]? with
        | some prev =>
          if w.src.cast.isNone && w.op == prev.op && w.elem == prev.elem && w.idx == prev.idx then
            s.overwritten.push (w.src.var, prev.src)
          else s.overwritten
        | none => s.overwritten
      let pending := if ct && ty w.src != some t.ty then {} else s.pending.insert x w
      { pending, overwritten }
    | none =>
      if s.pending.isEmpty || (!ct && !t.lay.holds && betweenStores ix e) then s else { s with pending := {} }
  | _ => catchall% { s with pending := {} }

private def coalesceStores (write : Expr → Option Store) (ix : PassCache.Facts.Index) (d : Decl) : Decl := Id.run do
  let types := Thunk.mk fun _ => d.tlMap
  let ty (a : Operand) := a.cast.or (types.get[a.var]?.map (·.ty))
  let pairs := (d.body.fold (stores write ix ty) {}).overwritten
  if pairs.isEmpty || !Imply.fresh (d.binders.map (·.1)) {} then return d
  let uses := Fuse.countUses {} d.body
  let mut sub : HashMap Var Operand := {}
  for (x, src) in pairs do
    if uses[x]? == some 1 then sub := sub.insert x (sub.getD src.var src)
  if sub.isEmpty then return d
  let body := d.body.map { bind := fun x t ct e k =>
    match sub[x]? with
    | some _ => k
    | none => .let x t ct (e.mapOps fun a => sub.getD a.var a) k }
  return Check.prune { d with body := (body.dce fun _ e => e matches .lit _ | .mk _ | .vmk ..).1 }

def uswaps (p : Program) (exts : List ExtFn) (ix : PassCache.Facts.Index) : Program :=
  let X := (p.addExtDefaults exts).extMap
  let A : HashMap Ty.Key AdtInfo := p.adtMap
  let ds := p.decls.map fun d =>
    let Γ : Thunk Layout.Env := Thunk.mk fun _ => Layout.envOf d
    coalesceStores (store? X A) ix (simp d (ok := fun t e => Layout.exprOk {} X A Γ.get t e))
  (p.withDecls ds).addUsedExtDefaults exts

def unboxArg (f : Lean.Name) (i : Nat) (boxed : HashMap Var Var) : Code → Code :=
  mapLets fun x t e => match e with
    | .call g xs => if g == f then some [(x, t, .call g (xs.set i ((xs[i]?.bind fun a => (boxed[a.var]?).map ({ a with var := · })).getD xs[i]!)))] else none
    | _ => none

def wordParam (fd : Decl) (i : Nat) (ju : Var) (boxed : HashMap Var Var) : Decl :=
  let p := fd.formals[i]!
  let tl : Place.TL := { key := .bounded .word p.tl.key, ty := p.tl.ty, lay := .usize }
  { fd with formals := fd.formals.set i { x := ju, tl, bound := p.bound }
            body := .let p.x p.tl false (.natBox (Operand.of ju)) (unboxArg fd.name i boxed fd.body) }

def counters (bits : Nat) (p : Program) (exts : List ExtFn) : Program × Array CounterEvent := Id.run do
  let mut decls := p.decls.toArray
  let callers := callerMap p
  let mo := Fresh.madeOf p.decls
  let idx : HashMap Lean.Name Nat := (List.range decls.size).foldl (fun m i => m.insertIfNew decls[i]!.name i) {}
  let mut log : Array CounterEvent := #[]
  for di in [0:decls.size] do
    let fd := decls[di]!
    let some base := fastBase? mo fd.name | continue
    let some ki := idx[base]? | continue
    unless onlyDispatchedBy mo callers fd.name do
      log := log.push (.cloneCall fd.name)
      continue
    let calls := fd.body.argVarsTo fd.name
    if calls.isEmpty then continue
    let ds := Version.lets {} fd.body
    let boxed : HashMap Var Var := natBoxes fd.keyMap ds
    let mut fd := fd
    let mut disp := decls[ki]!
    let some sj := slowJp? mo base disp.body | continue
    for i in [0:fd.formals.length] do
      let (j, t) := fd.formals[i]!.binder
      unless t.lay == .obj && calls.all (fun xs => (xs[i]?.bind (boxed[·]?)).isSome) do continue
      fd := wordParam fd i fd.firstVar boxed
      let n := disp.firstVar
      let (bu, big, g, u) := (n, n + 1, n + 2, n + 3)
      disp := { disp with body := mapFastCall fd.name (fun xs r rt ct =>
        .let bu (.usize) false (.lit (.int .usize (Narrow.smallMaxOn bits))) (.let big Place.TL.nat false (.natBox (Operand.of bu)) (.let g (.bool) false (.natCmp .le xs[i]! (Operand.of big) true)
          (.cases (Operand.of g) [(1, .let u (.natWord .usize) false (.natSmall .usize xs[i]!) (.let r.var rt ct (.call fd.name (xs.set i { xs[i]! with var := u })) (.ret r)))]
            (some (.jmp sj [])))))) disp.body }
      log := log.push (.narrowed fd.name j)
    decls := (decls.set! di fd).set! ki disp
  let ds := decls.toList.map (simp · (uswap := false))
  return ((p.withDecls ds).addUsedExtDefaults exts, log)

def smallArg (f : Lean.Name) (i : Nat) (tys : HashMap Var Ty) (c : Code) : StateM Nat Code :=
  Code.rewriteM (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e _ k => do
      let k ← k
      match e with
      | .call g xs =>
        if g != f then return .let x t ct e k
        let a := xs[i]!
        if tys[a.var]? == some .usize then return .let x t ct e k
        let n ← fresh
        return .let n (.natWord .usize) false (.natSmall .usize a) (.let x t ct (.call g (xs.set i { a with var := n })) k)
      | _ => return .let x t ct e k }) () c

def retypeJp (jp : JoinId) (k : Nat) (p q : Var) (m : HashMap Var Var) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite {
    jmp := fun _ j xs => if j == jp then .jmp j (xs.set k (if xs[k]!.var == p then { xs[k]! with var := q } else xs[k]!.map fun y => m.getD y y)) else .jmp j xs
    jp := fun _ j ps jc b r =>
      if j == jp then
        let t := (ps[k]?.map (·.2)).getD .nat
        .jp j (ps.set k (q, { key := .bounded .word t.key, ty := t.ty, lay := .usize })) (jc.reparam ps (ps.set k (q, { key := .bounded .word t.key, ty := t.ty, lay := .usize }))) (.let p t false (.natBox (Operand.of q)) b) r
      else .jp j ps jc b r }) () c

def jpBodies (c : Code) : List (JoinId × List (Var × Place.TL) × Code) := c.collect fun
  | .jp j ps _ b _ => [(j, ps, b)]
  | _ => []

def wordExpr (p : Var) (t : Place.TL) : Expr → Bool
  | .natCmp .. => true
  | e@(.conv c _) => c.kind t.key == .natSmall || !(Expr.vars e).contains p
  | .prim g xs => match uOps.find? (·.1 == g) with
    | some (_, i, _) => xs.zipIdx.all fun (x, j) => x.var != p || j == i
    | none => !xs.any (·.var == p)
  | .op (.arr .swap _) [a, _, _] => a.var != p
  | .op (.arr op _) xs =>
    if (op matches .get | .getBor | .set) && (xs.length == 2 || xs.length == 3) then
      xs.zipIdx.all fun (x, j) => x.var != p || j == 1
    else !xs.any (·.var == p)
  | .op _ xs => !xs.any (·.var == p)
  | e@(.lit _) | e@(.var _) | e@(.call ..) | e@(.ctor ..) | e@(.proj ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => !(Expr.vars e).contains p

def wordUses (p : Var) (jp : JoinId) (k : Nat) (loop : Bool) (c : Code) : Bool := Code.walk (ρ := Unit) (fun _ c fc =>
  if loop && !c.jumpsTo jp then true else match fc with
  | .let _ t _ e r => wordExpr p t e && r ()
  | .inc _ _ r | .dec _ r => r ()
  | .jp _ _ _ b r => b () && r ()
  | .cases x alts d => x.var != p && alts.all (·.2 ()) && d.all (· ())
  | .jmp j xs => xs.zipIdx.all fun (x, i) => x.var != p || (j == jp && i == k)
  | .ret x => x.var != p
  | .unreachable => true) () c

def litWords (ws : HashMap Var (Var × Nat)) (c : Code) : Code :=
  mapLets (fun x t e => (ws[x]?).map fun (w, n) => [(x, t, e), (w, .usize, .lit (.int .usize n))]) c

def jpCounters (bits : Nat) (d : Decl) : Decl × Array CounterEvent :=
  let bodyMap : HashMap JoinId Code := (jpBodies d.body).foldl (fun m (j, _, b) => if m.contains j then m else m.insert j b) {}
  let round (st : Decl × Array CounterEvent) : Decl × Array CounterEvent := Id.run do
    let mut d := st.1
    let mut log := st.2
    let ds := Version.lets {} d.body
    let keys := d.keyMap
    let boxed : HashMap Var Var := natBoxes keys ds
    let lits : HashMap Var Nat := ds.fold (init := {}) fun m x e => match e with | .lit (.nat n) => if n ≤ Narrow.smallMaxOn bits then m.insert x n else m | _ => m
    let jumps := d.body.jumpVars
    let jumpsBy : HashMap JoinId (List (JoinId × List Var)) := jumps.foldr (fun e m => m.insert e.1 (e :: m.getD e.1 [])) {}
    let cand := (Code.joins d.body).findSome? fun (jp, ps) =>
      let js := jumpsBy.getD jp []
      let body := bodyMap[jp]?
      ps.zipIdx.findSome? fun ((p, t), k) =>
        if t.lay == .obj && js.any (fun (_, xs) => xs[k]?.any (· != p))
          && js.all (fun (_, xs) => xs[k]?.any fun x => x == p || boxed.contains x || lits.contains x)
          && body.any (fun b => wordUses p jp k (b.jumpsTo jp) b) then some (jp, k, p) else none
    let some (jp, k, p) := cand | return st
    let q := d.firstVar
    let ls := dedup ((jumpsBy.getD jp []).filterMap fun (_, xs) => xs[k]?.bind fun x => (lits[x]?).map (x, ·))
    let ws : HashMap Var (Var × Nat) := ls.zipIdx.foldl (init := {}) fun m ((x, n), i) => m.insert x (q + 1 + i, n)
    let m := ws.fold (init := boxed) fun m x (w, _) => m.insert x w
    d := { d with body := retypeJp jp k p q m (litWords ws d.body) }
    log := log.push (.join d.name p jp)
    return (d, log)
  Fix.shrink (fun (d, _) => (Code.joins d.body).foldl (fun n (_, ps) => n + (ps.filter (·.2.lay == .obj)).length) 0) round (d, #[])

def cloneCounters (bits : Nat) (p : Program) (exts : List ExtFn) (jps := true) : Program × Array CounterEvent := Id.run do
  let mut decls := p.decls.toArray
  let callers := callerMap p
  let mo := Fresh.madeOf p.decls
  let idxs : HashMap Lean.Name (List Nat) := (List.range decls.size).foldl (fun m i => m.insert decls[i]!.name (i :: m.getD decls[i]!.name [])) {}
  let mut log : Array CounterEvent := #[]
  for di in [0:decls.size] do
    let some _ := fastBase? mo decls[di]!.name | continue
    for i in [0:decls[di]!.formals.length] do
      let fd := decls[di]!
      let p := fd.formals[i]!
      let (j, t) := p.binder
      unless t.lay == .obj && p.bound.isSome do continue
      let calls := fd.body.argVarsTo fd.name
      let boxed : HashMap Var Var := natBoxes fd.keyMap (Version.lets {} fd.body)
      let jps := Code.joins fd.body
      let jumps := fd.body.jumpVars
      let jpOf (a : Var) : Option (JoinId × Nat) := jps.findSome? fun (jp, ps) => (ps.findIdx? (·.1 == a)).map (jp, ·)
      let okJp (a : Var) : Bool := match jpOf a with
        | some (jp, k) => jumps.all fun (j', xs) => j' != jp || (xs[k]?.any fun x => x == a || x == j || (boxed[x]?).isSome)
        | none => false
      unless !calls.isEmpty && calls.all (fun xs => (xs[i]?.bind (boxed[·]?)).isSome || xs[i]? == some j || (xs[i]?.any okJp)) do continue
      let mut fd := fd
      let mut boxed := boxed
      let ju := fd.firstVar
      let mut fresh := ju + 1
      for xs in calls do
        let a := xs[i]!
        if (boxed[a]?).isNone && a != j then
          let some (jp, k) := jpOf a | continue
          let q := fresh
          fresh := fresh + 1
          fd := { fd with body := retypeJp jp k a q (boxed.insert j ju) fd.body }
          boxed := boxed.insert a q
      decls := decls.set! di (wordParam fd i ju (boxed.insert j ju))
      for dj in ((dedup (callers.getD fd.name [])).flatMap (idxs.getD · [])).mergeSort do
        let d' := decls[dj]!
        if dj == di then continue
        let tys := d'.tyMap
        decls := decls.set! dj { d' with body := ((smallArg fd.name i tys d'.body).run d'.firstVar).1 }
      log := log.push (.seeded fd.name j)
  for di in [0:if jps then decls.size else 0] do
    let (d, l) := jpCounters bits decls[di]!
    decls := decls.set! di d
    log := log ++ l
  let ds := decls.toList.map simp
  return ((p.withDecls ds).addUsedExtDefaults exts, log)

private structure Chains (body : Code) where
  jps : HashMap JoinId (List Var)
  root : Var → HashSet Var

private def chainsOf (body : Code) : Chains body :=
  let jps := jpParams {} body
  let high := Code.maxVar body
  ⟨jps, fun a =>
    let bound := max a high + 2
    Fix.shrink (fun c => bound - c.size) (step · jps body) (({} : HashSet Var).insert a)⟩
where
  jpParams (m : HashMap JoinId (List Var)) (c : Code) : HashMap JoinId (List Var) := Code.walk (fun m _ fc => match fc with
    | .jp j ps _ b k => k (b (m.insert j (ps.map (·.1))))
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k m
    | .cases _ alts d => alts.foldl (fun m a => a.2 m) ((d.map (· m)).getD m)
    | .jmp .. | .ret _ | .unreachable => m) m c
  step (c : HashSet Var) (jps : HashMap JoinId (List Var)) (code : Code) : HashSet Var := Code.walk (fun c _ fc => match fc with
    | .let x _ _ e k =>
      let source := match e with
        | .var y => some y.var
        | _ => catchall% chainWrite? e
      k (if source.any c.contains then c.insert x else c)
    | .inc _ _ k | .dec _ k => k c
    | .jp _ _ _ b k => k (b c)
    | .cases _ alts d => alts.foldl (fun c a => a.2 c) ((d.map (· c)).getD c)
    | .jmp j xs => (xs.zip ((jps[j]?).getD [])).foldl (fun c (x, p) => if c.contains x then c.insert p else c) c
    | .ret _ | .unreachable => c) c code

def chain (a : Var) (body : Code) : HashSet Var := (chainsOf body).root a

def wrapsToRet (s : HashSet Var) (c : Code) : Bool := Code.walk (fun s _ fc => match fc with
  | .ret y => s.contains y
  | .let y _ _ e k => match e with
    | .ctor .. | .mk _ | .vmk .. => (Expr.vars e).any s.contains && k (s.insert y)
    | .conv c _ => match c.layKind with
      | .box | .unbox | .retag | .reshape => (Expr.vars e).any s.contains && k (s.insert y)
      | .rebox | .natSmall | .natBox => false
    | .lit _ | .var _ | .call .. | .prim .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false
  | .dec y k => s.contains y && k s
  | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. => false) s c

def leaves (c : Code) : Bool := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .dec _ k => k ()
  | .ret _ => true
  | .let .. | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. => false) () c

def blocker (mo : Fresh.MadeMap) (fd : Decl) (i : Nat) (c : HashSet Var) (jps : HashMap JoinId (List Var)) (code : Code) : Option Reason :=
  Code.walk (ρ := Unit) (fun _ node fc => match fc with
  | .let x _ _ e fk => match node with
    | .let _ _ _ _ k => match e, k with
      | .ctor .., .ret y | .mk _, .ret y => if x == y.var then none else some (.built x)
      | _, _ => catchall%
          let here : Option Reason := match e with
            | .prim g xs =>
              let inC := xs.zipIdx.filter (c.contains ·.1)
              if inC.isEmpty then none
              else match chainIdx? g with
                | some wi => if inC.map (·.2) == [wi] then none else some (.passed inC.head!.1 (toString g) true)
                | none =>
                  if (Prim.op? g).any PrimOp.readsArray && inC.map (·.2) == (Prim.arg? g .arr).toList then none
                  else some (.passed inC.head!.1 (toString g) false)
            | .op (.excl o) xs =>
              let inC := xs.zipIdx.filter (c.contains ·.1)
              if inC.isEmpty then none
              else match exclIdx? o with
                | some wi => if inC.map (·.2) == [wi] then none else some (.passed inC.head!.1 (toString o.name) true)
                | none => some (.passed inC.head!.1 (toString o.name) false)
            | .call g xs =>
              let inC := xs.zipIdx.filter (c.contains ·.1)
              if g == fd.name then
                if xs[i]?.any c.contains && inC.length == 1 && inC.head!.2 == i then none
                else some (.selfCall i)
              else if inC.isEmpty then none
              else if (fastBase? mo fd.name).any (isSlowOf mo · g) && leaves k then none
              else some (.passed inC.head!.1 (toString g) false)
            | .var _ => none
            | .op (.arr op _) xs =>
              let inC := xs.zipIdx.filter (c.contains ·.1)
              if inC.isEmpty then none
              else if (aopWrite op || op.reads) && inC.map (·.2) == op.arrayArg.toList then none
              else if op matches .shrink && inC.map (·.2) == [0] then none
              else some (.arrayOp inC.head!.1 op)
            | .op o@(.late _) xs | .op o@(.fuse _) xs | .op o@(.lb _) xs | .op o@(.drop _) xs | .op o@(.cat _) xs =>
              let inC := xs.zipIdx.filter (c.contains ·.1)
              if inC.isEmpty then none else some (.passed inC.head!.1 o.what false)
            | .op (.clo o) xs =>
              let inC := xs.zipIdx.filter (c.contains ·.1)
              if inC.isEmpty then none else some (.passed inC.head!.1 (toString o.ext.name) false)
            | e@(.lit _) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.pap ..) | e@(.ap ..) | e@(.arith ..) | e@(.natCmp ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => (Expr.vars e).find? c.contains |>.map fun y => .ctor y
          if (e matches .ctor .. | .mk _ | .vmk ..) && (Expr.vars e).any c.contains && wrapsToRet {x} k then none
          else here <|> fk ()
    | _ => none
  | .jp _ _ _ b k => b () <|> k ()
  | .jmp j xs =>
    let ps := (jps[j]?).getD []
    (xs.zip ps).findSome? fun (x, p) =>
      if c.contains p && !c.contains x then some (.join p x) else none
  | .cases x alts d => if c.contains x then some (.cases x) else
      alts.findSome? (·.2 ()) <|> d.bind (· ())
  | .inc x _ k => if c.contains x then some (.counted x) else k ()
  | .dec _ k => k ()
  | .ret _ | .unreachable => none) () code

def stray (u : HashSet Var) (c : Code) : Option Reason := c.find? fun
  | .let _ _ _ (.op (.excl o@(.write _)) xs) _ =>
    if !((exclIdx? o).bind (xs[·]?) |>.any u.contains) then some (.stray o.name) else none
  | _ => none

def writesChain (c : HashSet Var) (code : Code) : Bool := code.any fun
  | .let _ _ _ e _ => (chainWrite? e).any c.contains
  | _ => false

def candidates (fd dispatcher : Decl) : List (Nat × Var) :=
  let chains := Thunk.mk fun _ => chainsOf fd.body
  (fd.formals.zip dispatcher.formals).zipIdx.filterMap fun ((p, _), i) =>
    let (a, t) := p.binder
    if !(t.lay == .obj || t.lay matches .arr _) || p.borrowed then none
    else
      let c := chains.get.root a
      if c.size > 1 && writesChain c fd.body then some (i, a) else none

def pushVars (c : Code) : HashSet Var := Code.para (fun _ fc => match fc with
  | .let x _ _ e s => match e with
    | .prim g _ => if (pushIdx? g).isSome || (Bounds.preserving.lookup g).isSome then s.insert x else s
    | .op (.arr op _) _ => if aopWrite op then s.insert x else s
    | .op (.excl o) _ => if o matches .uswap then s.insert x else s
    | .op (.late _) _ | .op (.fuse _) _ | .op (.lb _) _ | .op (.drop _) _ | .op (.cat _) _ | .op (.clo _) _ => s
    | .lit _ | .var _ | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => s
  | .inc _ _ s | .dec _ s => s
  | .jp _ _ _ b k => b.fold (·.insert ·) k
  | .cases _ alts d => alts.foldl (fun s pa => pa.2.fold (·.insert ·) s) (d.getD {})
  | .jmp .. | .ret _ | .unreachable => {}) c

def redispatch (slow base : Lean.Name) (ps : List Nat) (pv : HashSet Var) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite {
    «let» := fun _ x t ct e c k => match e, c with
      | .call g xs, .let _ _ _ _ (.ret r') =>
        if g == slow && x == r'.var && ps.any (fun i => xs[i]?.any pv.contains) then .let x t ct (.call base xs) (.ret r') else c
      | _, _ => .let x t ct e k }) () c

def writesFirst (c : HashSet Var) (code : Code) : Bool := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ e k => match e with
    | .prim g xs => ((chainIdx? g).bind (xs[·]?)).any c.contains || k ()
    | .op (.excl o) xs => ((exclIdx? o).bind (xs[·]?)).any c.contains || k ()
    | _ => catchall% k ()
  | .inc _ _ k | .dec _ k | .jp _ _ _ _ k => k ()
  | .cases _ alts d => (!alts.isEmpty || d.isSome) && alts.all (·.2 ()) && d.all (· ())
  | .unreachable => true
  | .jmp .. | .ret _ => false) () code

def arrayChain (c : HashSet Var) (code : Code) : Bool := !code.any fun
  | .let _ _ _ (.prim g xs) _ =>
    ((chainIdx? g).bind (xs[·]?)).any c.contains && !(Prim.op? g matches some (.arr .arr _))
  | .let _ _ _ (.op (.excl o) xs) _ =>
    ((exclIdx? o).bind (xs[·]?)).any c.contains && !(o matches .uswap | .write .uswap | .write (.arr .arr _))
  | .let _ _ _ (.op (.arr ..) _) _ => true
  | _ => catchall% false

def pureEntry (t : Place.TL) : Expr → Bool
  | .lit _ | .var _ | .arith .. | .natCmp .. | .field .. | .mk _ | .wide .. => true
  | .conv c _ => match c.kind t.key with
    | .natSmall | .natBox | .unbox => true
    | .box | .rebox | .retag | .reshape => false
  | .prim g _ => match Prim.op? g with
    | some (.arr _ op) => op.replayableRead
    | _ => false
  | _ => catchall% false

def entryTest (c : Code) : Option (List (Var × Place.TL × Bool × Expr) × Code) :=
  Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .let x t ct e k => if pureEntry t e then (k ()).map fun (ls, c) => ((x, t, ct, e) :: ls, c) else none
  | .cases .. => some ([], c)
  | _ => catchall% none) () c

def entryWay (fd : Decl) (i : Nat) (xs : List Operand) (m : Nat) : Option (List (Var × Place.TL × Bool × Expr) × (Code → Code → Code) × Nat) := do
  let (pa, t) ← fd.formals[i]?.map (·.binder)
  guard (t.lay == .obj)
  let c := chain pa fd.body
  guard (arrayChain c fd.body)
  if writesFirst c fd.body then return ([], fun copy _ => copy, m)
  let (pre, .cases x alts d) ← entryTest fd.body | none
  guard (alts.any (writesFirst c ·.2) || d.any (writesFirst c))
  let ren0 : HashMap Var Operand := (fd.params.zip xs).foldl (fun r ((p, _), y) => r.insert p y) {}
  let (ren, m) := pre.foldl (fun (r, j) (y, _, _, _) => (r.insert y (Operand.of j), j + 1)) (ren0, m)
  let pre := pre.map fun (y, t, ct, e) => ((Version.substOp ren (.of y)).var, t, ct, Version.substExpr ren e)
  let pick := fun (b copy slow : Code) => if writesFirst c b then copy else slow
  return (pre, fun copy slow => .cases (Version.substOp ren x) (alts.map fun (tag, b) => (tag, pick b copy slow)) (d.map (pick · copy slow)), m)

def defsT (m : HashMap Var (Place.TL × Bool × Expr)) (c : Code) : HashMap Var (Place.TL × Bool × Expr) := Code.walk (fun m _ fc => match fc with
  | .let x t ct e k => k (m.insert x (t, ct, e))
  | .jp _ _ _ b k => k (b m)
  | .cases _ alts d => alts.foldl (fun m pa => pa.2 m) ((d.map (· m)).getD m)
  | .inc _ _ k | .dec _ k => k m
  | .jmp .. | .ret _ | .unreachable => m) m c

def reservePushes (bits : Nat) : Nat := 2 ^ (bits * 3 / 8)

def reserveLimit (bits : Nat) : Nat := 2 ^ (bits * 5 / 8)

structure Reserve where
  c : Nat
  b : Var
  s : Var
  pushes : Nat
  sarr : Bool

def pushGuards (ds : HashMap Var (Place.TL × Bool × Expr)) (ju : Var) (c : HashSet Var) (g : Option Var) (code : Code) : List (Lean.Name × Option Var) :=
  Code.walk (fun g _ fc => match fc with
  | .let _ _ _ e k => match e with
    | .prim f xs => (if (pushIdx? f).any (xs[·]?.any (c.contains ·.var)) then [(f, g)] else []) ++ k g
    | .op (.arr op _) xs => (if (op matches .push | .pop) && xs[0]?.any (c.contains ·.var) then [(.anonymous, none)] else []) ++ k g
    | .op .. => k g
    | .lit _ | .var _ | .call .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => k g
  | .inc _ _ k | .dec _ k => k g
  | .jp _ _ _ b k => b g ++ k g
  | .cases x alts d =>
    let gt := match ds[x.var]? with | some (_, _, .arith .lt a b) => if a.var == ju then some b.var else g | _ => g
    let has0 := alts.any (·.1 == 0); let has1 := alts.any (·.1 == 1)
    alts.foldl (fun l pa => l ++ pa.2 (if pa.1 == 1 then gt else g))
      (match d with | some a => a (if has0 && !has1 then gt else g) | none => [])
  | .jmp .. | .ret _ | .unreachable => []) g code

partial def sliceD (fd : Decl) (ds : HashMap Var (Place.TL × Bool × Expr)) (xs : List Operand) (v : Var) : StateT (Var × List (Var × Place.TL × Bool × Expr)) Option Operand := do
  if let some i := (List.range fd.formals.length).find? (fd.formals[·]!.x == v) then
    if (Version.selfTail fd.name fd.body).all (·[i]?.map (·.var) == some v) then return xs[i]! else failure
  let some (ty, ct, e) := ds[v]? | failure
  let put (e' : Expr) : StateT (Var × List (Var × Place.TL × Bool × Expr)) Option Operand := do
    let (n, ls) ← get
    set (n + 1, ls ++ [(n, ty, ct, e')])
    return Operand.of n
  match e with
  | .lit l => put (.lit l)
  | .var y => do let y' ← sliceD fd ds xs y.var; return ({ var := y.var, cast := if ct then some ty.ty else y.cast } : Operand).subst fun _ => y'
  | .conv c y => match c.kind ty.key with
    | .natSmall | .natBox => do let y' ← sliceD fd ds xs y.var; put (.conv c (y.subst fun _ => y'))
    | .box | .unbox | .rebox | .retag | .reshape => failure
  | .arith op a b => do let a' ← sliceD fd ds xs a.var; let b' ← sliceD fd ds xs b.var; put (.arith op (a.subst fun _ => a') (b.subst fun _ => b'))
  | _ => catchall% failure

def reserve? (bits : Nat) (fd : Decl) (c : HashSet Var) : Option Reserve := do
  let ds := defsT {} fd.body
  let calls := Version.selfTail fd.name fd.body
  if calls.isEmpty then none
  for ci in List.range fd.formals.length do
    let (ju, ty) := fd.formals[ci]!.binder
    unless ty.lay == .usize do continue
    let steps := calls.map fun xs => (xs[ci]?.bind (ds[·.var]?)).bind fun
      | (_, _, .arith .add a b) => if a.var == ju then some b.var else if b.var == ju then some a.var else none
      | _ => none
    let some (some s) := steps.head? | continue
    unless steps.all (· == some s) && s != ju do continue
    let gs := pushGuards ds ju c none fd.body
    let some (f, some b) := gs.head? | continue
    unless gs.all (·.2 == some b) do continue
    let xs := fd.formals.map (Operand.of ·.x)
    unless ((do let _ ← sliceD fd ds xs b; sliceD fd ds xs s).run (0, [])).isSome do continue
    unless gs.length < reservePushes bits do continue
    return { c := ci, b, s, pushes := gs.length, sarr := Prim.op? f != some (.arr .arr .push) }
  none

def reserveTest (sj : JoinId) (g : Var) (k : Code) : Code := .cases (Operand.of g) [(1, k)] (some (.jmp sj []))

def reserveBody (bits pushes : Nat) (sarr : Bool) (b' s' u0 a : Operand) (sj : JoinId) (n : Var) (call : Code) : Code :=
  .let n (.usize) false (.lit (.int .usize 0)) <| .let (n + 1) (.usize) false (.lit (.int .usize (reserveLimit bits))) <|
  .let (n + 2) (.usize) false (.lit (.int .usize pushes)) <|
  .let (n + 5) (.bool) false (.arith .lt (Operand.of n) s') <| reserveTest sj (n + 5) <|
  .let (n + 6) (.bool) false (.arith .lt u0 b') <| reserveTest sj (n + 6) <|
  .let (n + 3) (.usize) false (.arith .subx b' u0) <|
  .let (n + 7) (.bool) false (.arith .le (Operand.of (n + 3)) (Operand.of (n + 1))) <| reserveTest sj (n + 7) <|
  .let (n + 4) (.usize) false (.arith .mul (Operand.of (n + 3)) (Operand.of (n + 2))) <|
  .let (n + 8) (.bool) false (.op (.excl (.spare sarr)) [a, Operand.of (n + 4)]) <| reserveTest sj (n + 8) call

def reserveTests (bits : Nat) (fd : Decl) (r : Reserve) (xs : List Operand) (a : Var) (sj : JoinId) (n : Var) (call : Code) : Code × Var := Id.run do
  let ds := defsT {} fd.body
  let some ((b', s'), (n, ls)) := (do let b' ← sliceD fd ds xs r.b; let s' ← sliceD fd ds xs r.s; pure (b', s')).run (n, [])
    | return (.jmp sj [], n)
  unless r.pushes < reservePushes bits do return (.jmp sj [], n)
  return (Code.wrapLets ls (reserveBody bits r.pushes r.sarr b' s' xs[r.c]! (Operand.of a) sj n call), n + 9)

abbrev Cands := HashMap Lean.Name (List (Nat × Var))

private inductive Role where
  | plain
  | worker (args : List (Nat × Var))
  | slow (base : Lean.Name) (args : List Nat)
  | dispatcher (fast : Lean.Name) (args : List (Nat × Var))
  deriving BEq, Hashable, ReflBEq, LawfulBEq

private structure Edit where
  role : Role := .plain
  redirects : List (Lean.Name × Lean.Name) := []
  deriving BEq, Hashable, ReflBEq, LawfulBEq

private def edits (mo : Fresh.MadeMap) (callers : HashMap Lean.Name (List Lean.Name)) (cands : Cands) : HashMap Lean.Name Edit := Id.run do
  if cands.isEmpty then return {}
  let byBase : HashMap Lean.Name (Lean.Name × List (Nat × Var)) := cands.fold (init := {}) fun m f cs =>
    match fastBase? mo f with
    | none => m
    | some b =>
      if (m[b]?).all (fun (g, _) => f.cmp g == .lt) then m.insert b (f, cs) else m
  let mut changes : HashMap Lean.Name Edit := {}
  let mut callers := callers
  for (base, (f, cs)) in byBase do
    changes := changes.insert base { role := .dispatcher f cs }
  for (n, _) in mo do
    let some base := Fresh.asOf mo n .slow | continue
    let some (_, cs) := byBase[base]? | continue
    callers := callers.insert base (n :: callers.getD base [])
    changes := changes.insert n { role := .slow base (cs.map (·.1)) }
  for (f, cs) in cands do
    changes := changes.insert f { role := .worker cs }
  for (f, _) in cands do
    let some base := fastBase? mo f | continue
    for caller in HashSet.ofList (callers.getD f []) do
      if caller == f || caller == base then continue
      let edit := changes.getD caller {}
      changes := changes.insert caller { edit with redirects := (f, base) :: edit.redirects }
  return changes

private def rewrite (bits : Nat) (p : Program) (mo : Fresh.MadeMap) (rsv : HashMap Lean.Name (List (Nat × Reserve)))
    (d : Decl) (edit : Edit) : Code :=
  let body := match edit.role with
    | .plain => d.body
    | .worker cs =>
      let chains := chainsOf d.body
      let c : HashSet Var := cs.foldl (fun s (_, a) => (chains.root a).fold (·.insert ·) s) {}
      mapLets (fun x t e => match e with
        | .prim g xs => match writes.find? (·.1 == g) with
          | some (_, wi, w) => if xs[wi]?.any c.contains then some [(x, t, .op (.excl (.write w)) xs)] else none
          | none => none
        | .op (.excl .uswap) xs => if xs[0]?.any (c.contains ·.var) then some [(x, t, .op (.excl (.write .uswap)) xs)] else none
        | _ => catchall% none) d.body
    | .slow b ps => redispatch d.name b ps (pushVars d.body) d.body
    | .dispatcher f cs =>
      let n := d.firstVar
      match slowJp? mo d.name d.body with
      | some sj =>
        let fd? := p.decl? f
        let reserves : Option (HashMap Nat Reserve) := (rsv[f]?).map fun rs =>
          rs.foldl (fun m (i, r) => m.insertIfNew i r) {}
        let j0 := d.firstJoin
        mapFastCall f (fun xs r rt ct =>
          let call := cs.foldl (init := (Code.let r.var rt ct (.call f xs) (.ret r), n + cs.length)) fun (k, m) (i, _) =>
            match reserves.bind (·[i]?), fd? with
            | some rs, some fd => reserveTests bits fd rs xs d.formals[i]!.x sj m k
            | _, _ => (k, m)
          ((cs.zipIdx.map fun ((i, _), k) => (n + k, i)).foldr (init := call) fun (g, i) (k, m) =>
            let (a, ta) := d.formals[i]!.binder
            match if k.jumpsTo sj then none else fd?.bind (entryWay · i xs m) with
            | some (pre, test, m) =>
              let (a2, a3, j, jc) := (m, m + 1, j0 + 2 * i, j0 + 2 * i + 1)
              let body := Code.jp j [(a2, ta)] {} (Code.mapVars (.uses fun y => if y = a then a2 else y) k)
                (.jp jc [] {} (.let a3 ta false (.op (.excl (.ensure true)) [Operand.of a]) (.jmp j [Operand.of a3]))
                  (.let g (.bool) false (.op (.excl .test) [Operand.of a]) (.cases (Operand.of g) [(1, .jmp j [Operand.of a])]
                    (some (Code.wrapLets pre (test (.jmp jc []) (.jmp sj [])))))))
              (body, m + 2)
            | none => (.let g (.bool) false (.op (.excl .test) [Operand.of a]) (.cases (Operand.of g) [(1, k)] (some (.jmp sj []))), m)).1) d.body
      | none => d.body
  if edit.redirects.isEmpty then body else
  let redirects := HashMap.ofList edit.redirects
  mapLets (fun x t e => match e with
    | .call g xs => redirects[g]?.map fun b => [(x, t, .call b xs)]
    | _ => catchall% none) body

def jpsOf (body : Code) : HashMap JoinId (List Var) := chainsOf.jpParams {} body

private structure Trial where
  cands : Cands
  log : Array UniqueEvent
  counted : RC.Outcome Program
  bad : Array (Lean.Name × Var × Reason) := #[]
  chains : HashMap Lean.Name (HashSet Var × List (Nat × Var × HashSet Var)) := {}

def uniqueness {σ : Type} (bits : Nat) (cfg : RC.Config σ) (p : Program) (exts : List ExtFn) : StateM σ (RC.Outcome Program × Array UniqueEvent) := do
  let p0 := p
  let p := p.addExtDefaults exts
  let callers := callerMap p
  let byName : HashMap Lean.Name Decl := p.declMap
  let mo := Fresh.madeOf p.decls
  let cands : Cands := p.decls.foldl (init := {}) fun cands d => match fastBase? mo d.name with
    | none => cands
    | some base => match byName[base]? with
      | none => cands
      | some b =>
        if (slowJp? mo base b.body).isNone then cands else
        if !(onlyDispatchedBy mo callers d.name || (b.params.map (·.2.lay) == d.formals.map (·.tl.lay) && b.ret.lay == d.ret.lay)) then cands else
        match candidates d b with
        | [] => cands
        | cs => cands.insert d.name cs
  let rsv : HashMap Lean.Name (List (Nat × Reserve)) := cands.fold (init := {}) fun rsv f cs => match byName[f]? with
    | none => rsv
    | some fd =>
      let chains := chainsOf fd.body
      match cs.filterMap fun (i, a) => (reserve? bits fd (chains.root a)).map (i, ·) with
      | [] => rsv
      | rs => rsv.insert f rs
  let slowParents := Thunk.mk fun _ => mo.fold (init := ({} : HashSet (Lean.Name × Lean.Name))) fun s n _ =>
    match Fresh.asOf mo n .slow with
    | some base => s.insert (base, n.getPrefix)
    | none => s
  let batch := cfg.batch p (rewrite bits p mo rsv)
  let refused? (cands : Cands) (v : RC.Preview (σ × batch.Cache) (batch.input (edits mo callers cands))) (log : Array UniqueEvent) : Option (Array UniqueEvent) := do
    guard (!cands.isEmpty)
    cands.foldM (init := log) fun log f cs => do
      let base ← fastBase? mo f
      let dd ← v.decl? base
      let w ← v.worker? f
      let passed (site x : Var) (route : RC.Preview.Route) : Option Reason :=
        let blocked (g : Lean.Name) := g != f && !isSlowOf mo base g
        let variants (g : Lean.Name) := blocked g && f.getPrefix != g && !slowParents.get.contains (base, g)
        let reject (target : String) := some (Reason.passed x s!"{target} at x_{site}" false)
        match route with
        | .direct g => if blocked g then reject (toString g) else none
        | .required g _ => if variants g then reject s!"a required variant of {g}" else none
        | .optional g _ => if variants g then reject s!"{g} or a unique variant" else none
      let chains := Thunk.mk fun _ => chainsOf w.decl.body
      let why ← cs.findSome? fun (i, a) => do
        guard ((w.decl.formals[i]?).any (·.x == a))
        let arg ← dd.formals[i]?
        if arg.borrowed then return UniqueEvent.kept f arg.x (.dispatcher arg.x)
        let reason ← w.find? (chains.get.root a) passed Reason.ctor
        return .kept f a reason
      return log.push why
  let badOf (cands : Cands) (log : Array UniqueEvent) (r : RC.Outcome Program) : Trial :=
    let q := r.value
    cands.fold (init := { cands, log, counted := r }) fun st f cs => match q.decl? f with
      | none => st
      | some fd =>
        let chains := chainsOf fd.body
        let roots := cs.map fun (i, a) => (i, a, chains.root a)
        let bad := roots.foldl (init := st.bad) fun bad (i, a, c) =>
          match blocker mo fd i c chains.jps fd.body with
          | some why => bad.push (f, a, why)
          | none => bad
        let u : HashSet Var := roots.foldl (fun s (_, _, c) => c.fold (·.insert ·) s) {}
        let bad := match stray u fd.body with
          | some why => bad.push (f, cs.head!.2, why)
          | none => bad
        let bad := match (fastBase? mo f).bind fun base => q.decl? base with
          | none => bad
          | some dd => cs.foldl (init := bad) fun bad (i, _) =>
            let p := dd.formals[i]!
            if p.borrowed || hasInc p.x dd.body then bad.push (f, p.x, .dispatcher p.x) else bad
        { st with bad, chains := if bad.isEmpty then st.chains.insert f (u, roots) else {} }
  let run (cands : Cands) (log : Array UniqueEvent) : StateM (σ × batch.Cache) Trial := do
    let v := batch.preview (edits mo callers cands)
    if let some log := refused? cands v log then
      return { cands := {}, log, counted := ← (batch.preview {}).confirm }
    return badOf cands log (← v.confirm)
  let step (st : Trial) :=
    if st.bad.isEmpty then pure st else
    run (st.bad.foldl (fun c (f, _, _) => c.erase f) st.cands) (st.bad.foldl (fun log (f, a, why) => log.push (.kept f a why)) st.log)
  let solve : StateM (σ × batch.Cache) Trial := do
    Fix.shrinkM (fun st => if st.bad.isEmpty then 0 else st.cands.size + 1) step (← run cands #[])
  let (trial, st, _) := solve (← get, batch.start)
  set st
  let cands := trial.cands
  let log := trial.log
  let r := trial.counted
  let log := cands.fold (init := log) fun log f cs => cs.foldl (init := log) fun log (i, a) =>
    let log := log.push (.hoisted f a)
    match (rsv[f]?.getD []).find? (·.1 == i) with
    | some (_, r) => log.push (.reserve f a r.pushes r.b)
    | none => log
  let q := r.value
  let q := q.mapDecls fun (d : Decl) => match trial.chains[d.name]? with
    | some (u, roots) =>
      let nocap : HashSet Var := (rsv.getD d.name []).foldl (init := {}) fun s (i, _) =>
        match roots.lookup i with | some (_, c) => c.fold (·.insert ·) s | none => s
      { d with writes := guardedWrites d.body u nocap }
    | none => d
  return ({ r with value := q.keepUsedExts p0.extMap.contains }, log)

namespace Siblings

private abbrev Slots := HashMap Slot Ty

private def records (p : Program) : HashMap Lean.Name Slots := Id.run do
  let mut out := {}
  for h in p.heads do
    let some ind := h.ind | continue
    let [c] := h.ctors | continue
    unless ind.ctors == [c.name] && !ind.impl && h.trivial.isNone && h.trivialFail.isNone &&
        h.impure == some .obj && c.fail.isNone do continue
    let mut slots : Slots := {}
    for s in c.slots do
      let some l := s.slot? | continue
      if let .scalar _ _ none := l then continue
      let l := l.fill .obj
      slots := slots.insert (l.withTy .obj) l.ty
    out := out.insert h.name slots
  return out

private def layout? (p : Program) (boxed : HashMap Lean.Name Slots) (t : Place.TL) : Option Slots := do
  match t.lay with
  | .obj =>
    let (h, _) ← t.key.spine?
    boxed[h]?
  | .adt k =>
    let a ← p.adt? k
    let [c] := a.ctors | none
    guard (!a.byValue && c.lean matches .ctor _)
    return c.cellSlots.foldl (fun m (l, t) => m.insert (l.withTy .obj) t) {}
  | _ => catchall% none

private def matchesSlot (slots : Slots) (s : Slot) (t : Ty) : Bool :=
  slots[s.withTy .obj]?.any (·.sameRep t) && match s with
    | .obj _ => t.isObj
    | .usize _ | .scalar .. => s.ty.sameRep t

private structure Reads where
  wrap : Code → Code
  ref : Bool
  only : Option Slot

private def Reads.append (a b : Reads) : Reads :=
  { wrap := a.wrap ∘ b.wrap, ref := a.ref || b.ref, only := if a.only == b.only then a.only else none }

private structure Flow where
  exits : HashSet (Option JoinId)
  blocked : HashSet Var := {}
  reads : HashMap Var Reads := {}
  build : HashSet Var → Code

private def Flow.stop (f : Flow) : Flow :=
  { f with reads := {}, blocked := f.reads.fold (fun s x _ => s.insert x) f.blocked }

private def Flow.sequence (a b : Flow) (exits : HashSet (Option JoinId)) (emit : Code → Code → Code) : Flow := Id.run do
  let ⟨_, ba, ra, ka⟩ := a
  let ⟨_, bb, rb, kb⟩ := b
  let blocked := ba.union bb
  let swap := ra.size < rb.size
  let (big, small) := if swap then (rb, ra) else (ra, rb)
  let mut reads := big
  let mut move := #[]
  for (x, r) in small do
    if blocked.contains x then continue
    match reads[x]? with
    | none => reads := reads.insert x r
    | some s =>
      let (left, right) := if swap then (r, s) else (s, r)
      let both := left.append right
      reads := reads.insert x both
      if left.ref && both.only.isNone then move := move.push (x, both)
  move := move.qsort (fun q r => q.1 < r.1)
  return { exits, blocked, reads, build := fun outer =>
    let here := move.foldl (fun s (x, _) => s.insert x) outer
    let body := emit (ka here) (kb here)
    move.foldr (fun (x, rs) k => if outer.contains x then k else rs.wrap k) body }

private def schedule (owners : HashMap Var Slots) (body : Code) : Flow :=
  let block (xs : HashSet Var) (x : Var) := if owners.contains x then xs.insert x else xs
  Code.para (fun c f => match f with
    | .let x t ct e k => Id.run do
      let ⟨exits, blocked, reads, tail⟩ := k
      let blocked := blocked.erase x
      let reads := reads.erase x
      if let .proj s y := e then
        if !ct && y.cast.isNone && !blocked.contains y.var &&
            owners[y.var]?.any (matchesSlot · s t.lay) then
          let read : Reads := ⟨.let x t false e, t.lay.isObj, some s⟩
          let rest := reads[y.var]?
          let both := rest.elim read read.append
          let build (moved : HashSet Var) : Code :=
            if moved.contains y.var then tail moved
            else if read.ref && both.only.isNone then both.wrap (tail (moved.insert y.var))
            else read.wrap (tail moved)
          return { exits, blocked, reads := reads.insert y.var both, build }
      return { exits, reads, blocked := e.vars.foldl block blocked, build := fun moved => .let x t ct e (tail moved) }
    | .jp j ps ct b k =>
      let b := { b with reads := ps.foldl (fun m p => m.erase p.1) b.reads }
      let exits := (k.exits.union b.exits).erase (some j)
      let always := k.exits.size == 1 && k.exits.contains (some j) && !b.exits.contains (some j)
      Flow.sequence k (if always then b else b.stop) exits fun k b => .jp j ps ct b k
    | .cases x alts d => Id.run do
      let mut blocked := block {} x.var
      let mut exits := {}
      for f in alts.map (·.2) ++ d.toList do
        exits := exits.union f.exits
        blocked := blocked.union f.stop.blocked
      let code := Code.cases x (alts.map fun (i, a) => (i, a.build {})) (d.map (·.build {}))
      return { exits, blocked, build := fun _ => code }
    | .jmp j xs => { exits := {some j}, blocked := xs.foldl (fun u x => block u x.var) {}, build := fun _ => c }
    | .ret x => { exits := {none}, blocked := block {} x, build := fun _ => c }
    | .unreachable | .inc .. | .dec .. => { exits := {none}, build := fun _ => c }) body

private def candidates (body : Code) : HashSet Var :=
  let scan (acc : Option (HashMap Var Slot × HashSet Var)) (c : Code) := do
    let (seen, found) ← acc
    match c with
    | .let _ _ false (.proj s y) _ =>
      match seen[y.var]? with
      | none => some (seen.insert y.var s, found)
      | some u => some (seen, if u == s then found else found.insert y.var)
    | .inc .. | .dec .. | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _
    | .let _ _ _ (.op (.late _) _) _ | .let _ _ _ (.op (.lb _) _) _ | .let _ _ _ (.op (.drop _) _) _ => none
    | .jp _ _ ct .. => if ct == {} then acc else none
    | _ => catchall% acc
  ((body.fold scan (some ({}, {}))).map Prod.snd).getD {}

def program (p : Program) : Program :=
  let boxed := records p
  p.mapDecls fun d => Id.run do
    let wanted := (d.borrowed ++ d.lent).foldl (·.erase ·) (candidates d.body)
    if wanted.isEmpty then return d
    let bs := d.binders
    unless Imply.fresh (bs.map (·.1)) {} && bs.all (·.2.facts.inPlace.isEmpty) do return d
    let owners := bs.foldl (fun (m : HashMap Var Slots) (x, t) =>
      if !wanted.contains x then m else
      match layout? p boxed t with
      | some slots => m.insert x slots
      | none => m) {}
    if owners.isEmpty then return d
    return { d with body := (schedule owners d.body).build {} }

end Siblings

end Hpl.Hoist

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def uswaps : Pass Unit Unit phU phU where
  name := "uswaps"
  Params := List ExtFn × PassCache.Facts.Index
  params c _ := (c.pre.hexts, c.facts.index)
  enabled c := !c.flags.off .hoist
  run prm _ p := return (.out (Hoist.uswaps p prm.1 prm.2), ())

def hoistLate : Pass Unit Unit phC phC :=
  let ks : List Knob := [.hoist, .jpctr]
  withJpContracts {
    name := "hoist-late"
    Params := Nat × List ExtFn × Gates
    params c _ := (c.flags.word, c.pre.hexts, gates ks c)
    enabled c := !c.flags.off .hoist
    finish := .snapS
    run := fun (bits, hexts, g) _ p => return (.out (← reported .counters (Hoist.cloneCounters bits p hexts (jps := !g.off .jpctr))), ()) }

structure RcInsertP where
  word : Nat
  gates : Gates
  hexts : List ExtFn
  rules : Unique.Rules

def rcInsert : Pass FactScope Unit phU phC :=
  let ks : List Knob := [.projBorrow, .borrow, .unique, .projUniq, .reuse, .paramReset, .jpBorrow, .hoist]
  { name := "rc-insert"
    Params := RcInsertP
    params c t := { word := c.flags.word, gates := gates ks c, hexts := c.pre.hexts, rules := Unique.Rules.of t }
    run := fun prm scope unboxed => do
      let off := prm.gates.off
      let unboxed := if off .hoist then unboxed else Hoist.Siblings.program unboxed
      let inst := scope.instances unboxed
      let walk (q : Program) := scope.factsMemo prm.rules q
      let (uniqOf, seed, memo) : Std.HashMap Name (List Nat) × RC.UniqSites × Option Unique.FactsMemo ←
        if off .projBorrow || off .borrow || off .unique || off .projUniq then pure ({}, {}, none) else do
        let (trial, _) ← ofExcept <| Except.mapError RC.HashClash.text <| RC.countsChecked (modes := !off .unique) (reuse := !off .reuse) (fixed := scope.rcFixed) (paramReset := !off .paramReset) (projOwn := true)
          (jpb := !off .jpBorrow) (outside := scope.visible inst) (inst := inst.contains) unboxed
        let (trial, memo) := (walk trial).run none
        pure (trial.prog.decls.foldl (fun m d =>
          let targets := d.uniq
          m.insert d.name (d.formals.filterMap fun p => if targets.contains p.x || d.releases.isExclusive p.x || p.assumed then some p.x else none)) {},
          scope.uniqSites trial.prog trial.offers, memo)
      let (ms, transfers) := if off .borrow || off .projBorrow then (Unique.modes unboxed scope.rcFixed, {})
        else Unique.analyzeModes unboxed (.ownership scope.rcFixed .both)
      let req : RC.UniqReq (Option Unique.FactsMemo) := {
        seed := fun f x => seed.getD (f, [], x) []
        uses := Unique.uniqUses
        confirm := fun q => do
          let w ← walk q
          return scope.uniqSites w.prog w.offers }
      let cfg : RC.Config (Option Unique.FactsMemo) := {
        modes := !off .unique, reuse := !off .reuse, borrow := !off .borrow, fixed := scope.rcFixed
        paramReset := !off .paramReset, projOwn := off .projBorrow, uniq := (uniqOf.getD · []), jpb := !off .jpBorrow
        outside := scope.visible inst, transfers, inst := inst.contains, uniq? := if off .unique then none else some req }
      let (r, hoisted) := (if off .hoist then (cfg.run unboxed).map (·, #[]) else Hoist.uniqueness prm.word cfg unboxed prm.hexts).run' memo
      let (prog, ulog) ← ofExcept (RC.program r)
      unless hoisted.isEmpty do events (.hoistUnique hoisted)
      emit "rc" ulog
      emit "modes" (Unique.modeRecords prog ms)
      return (.out prog, ()) }

structure HoistP where
  word : Nat
  gates : Gates
  hexts : List ExtFn

def hoist : Pass Unit Unit phN phN :=
  let ks : List Knob := [.hoist]
  { name := "hoist"
    Params := HoistP
    params c _ := { word := c.flags.word, gates := gates ks c, hexts := c.pre.hexts }
    finish := .snapS
    run := fun prm _ narrowed => return (.out (← reported .counters (if prm.gates.off .hoist then (narrowed, #[]) else Hoist.counters prm.word narrowed prm.hexts)), ()) }

end Hpl.Pipeline.Passes
