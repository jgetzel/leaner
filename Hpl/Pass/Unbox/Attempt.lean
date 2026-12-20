module

public import Hpl.Pass.PassTypes
import Hpl.Front.Fresh
import Hpl.Front.Rep
import Hpl.Front.IRUtil
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Unbox.Code
import Hpl.Pass.Unbox.Facts
import Hpl.Pass.Realize

public section

namespace Hpl.Unbox

open Std

def seenRun (ctx : Ctx) (params : List (Var × Place.TL)) (body : Code) (dce : Bool := true) : Except Error (Code × St) :=
  let next := max (params.foldl (fun m (x, _) => max m x) 0) (Code.maxVar body) + 1
  Realize.run { rebuild := false, dce } ctx params next body

def seenOf (ctx : Ctx) (params : List (Var × Place.TL)) (body : Code) (dce : Bool := true) : Code :=
  match seenRun ctx params body dce with
  | .ok (b, _) => b
  | .error _ => body

def rewriteLoop (ctx : Ctx) (d : Decl) (params : List (Var × Place.TL)) (objJps : List Var) (mk : HashMap Var Ty → St) :
    Nat → HashMap Var Ty → Except Error (Code × St × Option (Except Error (Code × St)))
  | fuel, hints => do
    let (b, st) ← (code d.body ctx).run (mk hints)
    match fuel with
    | 0 => pure (b, st, none)
    | fuel + 1 =>
      let more := objJps.filterMap fun p =>
        if hints.contains p then none else match st.passed.getD p [] with
          | t :: ts => if (t.isScalar || t.movable) && ts.all (· == t) then some (p, t) else none
          | [] => none
      if !more.isEmpty then rewriteLoop ctx d params objJps mk fuel (more.foldl (fun m (p, t) => m.insert p t) hints) else
      let seen := seenRun ctx params b
      let db := match seen with | .ok (c, _) => c | .error _ => b
      let cells := (cellSums ctx db).filter fun x => hints.contains x && !ctx.params.contains x
      if cells.isEmpty then pure (b, st, some seen) else
      rewriteLoop ctx d params objJps mk fuel (cells.foldl (·.erase ·) hints)

private def joinInputs (body : Code) (keys : HashMap Var Ty.Lean) (defs : HashMap Var Expr) :
    HashMap (JoinId × Nat) (Option Ty.Lean) :=
  body.fold (fun m c => match c with
    | .jmp j xs => xs.zipIdx.foldl (fun m (x, i) =>
      let key := do
        let k ← keys[x.var]?
        guard (k != .erasedTy && (defs[x.var]?.bind Placeholder.of?).isNone)
        (← m.getD (j, i) (some .anyTy)).mergeEvidence? k
      m.insert (j, i) key) m
    | _ => catchall% m) {}

private def joinHints (body : Code) (keys : HashMap Var Ty.Lean) (hints : HashMap Var Ty) : List Var × HashMap Var Ty :=
  let facts := Thunk.mk fun _ => body.defUses .altsFirst
  let inputs := Thunk.mk fun _ => joinInputs body keys facts.get.1
  let demand (j : JoinId) (ps : List (Var × Place.TL)) (hints : HashMap Var Ty) (b : Code) :=
    let params := Thunk.mk fun _ => HashMap.ofList (ps.zipIdx.map fun ((x, t), i) => (x, t, i))
    let accepts (x : Var) (t : Place.TL) : Option Unit := do
      let (p, i) ← params.get[x]?
      guard (p.lay == .obj && p.key != .erasedTy && t.key != .erasedTy && facts.get.2[x]? == some 1)
      let k ← p.key.mergeEvidence? t.key
      let fromJumps ← inputs.get[(j, i)]?.join
      let key ← k.mergeEvidence? fromJumps
      guard ((Rep.leanOf key).sameRep t.lay)
    Code.walk (fun (m : HashMap Var Ty) _ fc => match fc with
      | .let _ t _ (.conv c a) k =>
        let take := a.cast.isNone && c.dst.isScalar && c.dst.sameRep t.lay && c.kind t.key == .unbox &&
          !m.contains a.var && (accepts a.var t).isSome
        k (if take then m.insert a.var c.dst else m)
      | .let _ _ _ _ k => k m
      | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable | .inc .. | .dec .. => m) hints b
  body.fold (fun s c => match c with
    | .jp j ps jc b _ =>
      let objs := ps.filterMap fun (x, t) => if t.lay == .obj then some x else none
      (objs ++ s.1, if jc == {} && !objs.isEmpty then demand j ps s.2 b else s.2)
    | _ => catchall% s) ([], hints)

def rewriteBody (ctx : Ctx) (d : Decl) (ps : List Ty) : Except Error (Code × Code) := do
  let params := newParams d ps
  let tys : HashMap Var Ty := params.foldl (fun m q => m.insert q.1 q.2.lay) {}
  let next := d.firstVar
  let keys := d.keyMap
  let (objJps, hints) := joinHints d.body keys d.wants
  let mk (hints : HashMap Var Ty) : St := { next, tys, keys, hints }
  let (b, st, seenB) ← rewriteLoop ctx d params objJps mk (objJps.length + hints.size) hints
  let clean (s : St) (c : Code) := (Code.dce (pure? ctx.onces s.keys) c).1
  let body := clean st b
  let (seen, rst) ← match seenB with
    | some r => if lets body == lets b then r else seenRun ctx params body
    | none => seenRun ctx params body
  let keep := storedArrays ctx { st with tys := rst.tys, made := rst.made } seen
  let (body, seen) ← if keep.isEmpty then pure (body, seen) else do
    let (b', st') ← (code d.body ctx).run (mk (keep.foldl (fun m x => m.insert x .obj) st.hints))
    let stored := clean st' b'
    let ss := seenOf ctx params stored
    pure (stored, ss)
  bodyCheck d.name params body
  pure (body, seen)

def entryBody (fn : Lean.Name) (cv : Var) (held : List (Nat × Ty × Ty.Lean)) (args passed : List Var) (wants : List Ty) (call : List Operand → Expr) (r : Ty) (rk : Ty.Lean) :
    M Code := do
  if held.length + args.length + passed.length != wants.length then
    bug s!"unbox: an entry passes {held.length + args.length + passed.length} arguments, its callee takes {wants.length}"
  else
    let hs ← (held.zip wants).mapM fun ((i, ty, key), want) => do
      let y ← emit key ty (.op (.clo (.get (i + 1))) [.of cv])
      asTy y want (.capture fn i) key
    let as ← (args.zip (wants.drop held.length)).zipIdx.mapM fun ((x, t), i) => asTy x t (.arg fn (held.length + i))
    let y ← emit rk r (call ((hs ++ as ++ passed).map Operand.of))
    let y' ← asTy y (← read).ret (.result fn) rk
    return Code.wrapPlainArr (← takePre) (.ret (.of y'))

def runEntry (cx : Ctx) (params : List (Var × Place.TL)) (next : Nat) (m : M Code) : Except Error Code := do
  let next := max next (params.foldl (fun n q => max n q.1) 0 + 1)
  let keys : HashMap Var Ty.Lean := params.foldl (fun m (x, t) => m.insert x t.key) {}
  let (body, _) ← (m cx).run { next, keys, tys := params.foldl (fun m q => m.insert q.1 q.2.lay) {} }
  bodyCheck cx.decl params body
  pure body
structure Att where
  p : Program
  word : Nat
  mades : HashMap Lean.Name (List (Lean.Name × Made))
  datas : Ty.Datas
  keys : HashMap Lean.Name ((List Ty.Lean × Ty.Lean) × List Nat)
  flatFns : HashSet Lean.Name
  flatSigs : HashMap Lean.Name (List Ty × Ty)
  exts : HashMap Lean.Name ExtFn
  adts : HashMap Ty.Key AdtInfo
  shaped : Std.HashSet Ty.Key
  held : Ty.Held
  sigs : HashMap Lean.Name (List Ty × Ty)
  workers : HashMap Lean.Name Lean.Name
  refined : Std.HashSet Lean.Name
  cloEntries : HashMap (Lean.Name × Nat) (Lean.Name × List Ty)
  loops : HashSet Lean.Name
  entry : HashMap Lean.Name (HashSet Lean.Name)
  onces : Std.HashSet Lean.Name
  cloTarget : Lean.Name → Nat → Nat → Option (Lean.Name × List Ty)
  voids : Lean.Name → List Nat
  sites : Boundary.Sigs := {}
  entryHints : HashMap Lean.Name (List (Var × Ty) × Option Ty)
  want : Ty.Lean → Option Ty := fun _ => none

def Att.protectedLayout (a : Att) (t : Ty) : Bool :=
  !a.p.unboxed.isEmpty && t.holdsStructIn a.held a.p.unboxed

def Att.madeOf (a : Att) (n : Lean.Name) : List (Lean.Name × Made) :=
  a.mades.getD n []

def Att.libBase (a : Att) (n : Lean.Name) : Option Lean.Name :=
  match a.mades[n]? with
  | some ((b, .lib) :: _) => some b
  | _ => none

def Att.cloEntryOf (a : Att) (n : Lean.Name) : Option (Lean.Name × Nat) :=
  match a.madeOf n with
  | (g, .clo k) :: _ => some (g, k)
  | _ => none

private def Att.guardEntry (a : Att) (entry : Lean.Name) (captured : Nat) :
    Option (Lean.Name × Lean.Name × Nat) := do
  let (base, fixed) ← a.cloEntryOf entry
  guard (fixed == captured)
  let (name, slots) ← a.cloEntries[(base, fixed)]?
  guard (name == entry && (slots.take fixed).all (· == .obj))
  let (worker, _) ← a.cloTarget base slots.length fixed
  return (base, worker, slots.length)

def Att.ctx (a : Att) (d : Decl) : Ctx :=
  { decl := d.name, datas := a.datas, keys := (a.keys[·]?), result := d.ret.key, sigs := a.sigs, workers := a.workers, exts := a.exts, ret := (newSig d).2, word := a.word, adts := a.adts, shaped := a.shaped,
    params := d.formals.map (·.x), cloEntries := a.cloEntries, guardEntry := a.guardEntry, refined := a.refined, onces := a.onces,
    protectedLayout := a.protectedLayout, sites := a.sites, want := a.want, self := a.workers.getD d.name d.name }

def Att.entryCtx (a : Att) (name : Lean.Name) (ret : Ty) (params : List Var) : Ctx :=
  { decl := name, datas := a.datas, keys := (a.keys[·]?), sigs := a.sigs, workers := a.workers, exts := a.exts, ret, word := a.word, adts := a.adts, shaped := a.shaped, params, sites := a.sites, self := name }

def Att.cycle (a : Att) (d : Decl) : Option (HashSet Lean.Name) :=
  (a.entry.get? d.name).map fun cyc => cyc.toList.foldl (fun c f => c.insert (Made.hpl.name f)) cyc

def Att.convs (a : Att) (d : Decl) (body : Code) : List Crossing :=
  let skip : Code → Bool := match a.cycle d with | some s => leaves s | none => fun _ => false
  conversions a.libBase a.adts a.shaped body skip body

def Att.convNotes (a : Att) (d : Decl) (convs : List Crossing) : List Remark :=
  convs.map fun c => { decl := d.name, site := c.site, reason := .conv c (if d.global.isSome then .global else .body (c.refuses && a.loops.contains d.name)) }

def Att.convRemarks (a : Att) (decl : Lean.Name) (o : Origin) (body : Code) : List Remark :=
  (conversions a.libBase a.adts a.shaped body (fun _ => false) body).map fun c => { decl, site := c.site, reason := .conv c o }

private def withoutLostGuards? (d worker : Decl) : Option Decl := Id.run do
  let guards := d.body.fold (fun (g : HashMap Var Var) c => match c with
    | .let x _ _ (.op (.clo (.test ..)) [_]) _ => g.insert x x
    | .let x _ _ (.var y) _ => match g[y.var]? with | some v => g.insert x v | none => g
    | _ => catchall% g) {}
  if guards.isEmpty then return none
  let tests (c : Code) := c.collect fun
    | .cases x alts dflt => if (guardAlts true alts dflt).isSome then guards[x.var]?.toList else []
    | _ => catchall% []
  let lost := (tests worker.body).foldl (·.erase ·) (tests d.body)
  if lost.isEmpty then return none
  let body := Code.rewrite (Code.Hooks.toRewrite {
    cases := fun _ x alts dflt =>
      match guardAlts (guards[x.var]?.any lost.contains) alts dflt with
      | some (slow, _) => slow
      | none => .cases x alts dflt }) () d.body
  return some { d with body }

def leanEntrySource (d worker : Decl) : Decl :=
  (withoutLostGuards? d worker).getD d

private def leanForwarding (body : Code) : Bool :=
  Code.walk (fun (guards : HashSet Var) _ fc => match fc with
    | .let x _ ct (.op (.clo (.test ..)) [_]) k =>
      !ct && k (guards.insert x)
    | .let x _ ct (.var y) k =>
      k (if !ct && y.cast.isNone && guards.contains y.var then guards.insert x else guards)
    | .let _ _ _ (.lit ..) k | .let _ _ _ (.proj ..) k | .let _ _ _ (.ap ..) k => k guards
    | .let _ t _ (.conv c _) k =>
      match c.kind t.key with
      | .box | .unbox => c.held.isScalar && k guards
      | .rebox | .natBox | .natSmall | .retag | .reshape => false
    | .let .. | .inc .. | .dec .. => catchall% false
    | .jp _ _ _ b k => b guards && k guards
    | .cases y alts dflt =>
      match guardAlts (y.cast.isNone && guards.contains y.var) alts dflt with
      | some (slow, _) => slow guards
      | none => alts.all (·.2 guards) && dflt.all (· guards)
    | .ret .. | .jmp .. | .unreachable => true) {} body

private def forwardingBody? (ctx : Ctx) (d : Decl) (ps : List Ty) : Option (Code × Code) := do
  guard (leanForwarding d.body)
  let (body, seen) ← (rewriteBody ctx d.clearWants ps).toOption
  guard (leanForwarding seen && (withoutLostGuards? d { d with body }).isNone)
  return (body, seen)

def Att.worker (a : Att) (d : Decl) : Except Error (Decl × Code) := do
  let (bs, seen) ← rewriteBody (a.ctx d) d (newSig d).1
  let formals := newFormals d (newSig d).1
  let params := formals.map Decl.Param.binder
  let worker := Decl.clearWants { d with formals, ret := d.ret.relay (newSig d).2, body := bs, name := a.workers.getD d.name d.name, made := if a.workers.contains d.name then (d.name, .hpl) :: d.made else d.made, internal := d.internal || a.workers.contains d.name }
  if !a.workers.contains d.name && !a.flatFns.contains d.name && !a.flatSigs.contains d.name &&
      d.ret.want.isNone && d.params.all (·.2.want.isNone) && deepConversion a.adts seen a.shaped && !leanForwarding seen then
    let source := leanEntrySource d worker
    if let some (body, seen) := forwardingBody? (a.ctx d) source (newSig d).1 then
      return ({ worker with body }, if (newParams source (newSig d).1).map (fun (x, t) => (x, t.lay, t.key)) == params.map (fun (x, t) => (x, t.lay, t.key)) then seen else seenOf (a.ctx d) params body)
  return (worker, seen)

def Att.forLean (a : Att) (d worker : Decl) : Except Error (List Decl × List Remark) := do
  unless a.workers.contains d.name do return ([], [])
  let leanRet := Boundary.Site.leanResult.lay d.ret.lay
  let ctx := { a.ctx d with ret := leanRet, self := d.name }
  let entry (body seen : Code) (o : Origin) := ([Decl.clearWants { d with body }], a.convRemarks d.name o seen)
  let leanPs := d.params.map (Boundary.Site.leanParam.lay ·.2.lay)
  let deep := (worker.params.zip leanPs).any fun ((_, t), p) => t.lay != p && deepTy a.adts t.lay
  let small := lets d.body ≤ 64
  if small || deep then
    let d := leanEntrySource d worker
    if deep then
      if let some (body, seen) := forwardingBody? ctx d leanPs then return entry body seen .leanCopy
    if small then
      let dt := dropSumSig d
      if (newSig dt).1 == leanPs && dt.ret.want.isNone then
        let (body, seen) ← rewriteBody ctx dt leanPs
        return entry body seen .leanCopy
      if deep then
        let reads := cellValues a.exts {} d.body
        let src := d.keepWants fun x t => !(reads.contains x && deepTy a.adts t)
        let (body, sb) ← rewriteBody ctx src leanPs
        unless deepConversion a.adts sb a.shaped || (sb.any fun | .let _ t _ (.conv c _) _ => c.kind t.key == .box | _ => catchall% false) do
          return entry body sb .leanCopy
  let body ← runEntry ctx d.params d.firstVar
    (entryBody worker.name 0 [] (d.formals.map (·.x)) [] (newSig d).1 (.call worker.name) (newSig d).2 d.ret.key)
  return entry body (seenOf ctx d.params body false) .wrapper

def Att.declStep (a : Att) (d : Decl) : Except Error (List Decl × List Remark) := do
  let (w, sw) ← a.worker d
  let fl ← a.forLean d w
  pure (w :: fl.1, a.convNotes d (a.convs d sw) ++ fl.2)

def collect {α β : Type} (f : α → Except Error (Option (Decl × β))) : List α → Except Error (List (Decl × β))
  | [] => pure []
  | x :: xs => do
    let r ← f x
    let rs ← collect f xs
    pure (match r with | some y => y :: rs | none => rs)

def cloParams (vs : List Nat) (cps : List Ty) (dparams : List (Var × Place.TL)) (nv : Nat) :
    List (Var × Place.TL) × List (Var × Place.TL) × List (Var × Place.TL) × Nat :=
  cps.zipIdx.foldl (fun (st : List (Var × Place.TL) × List (Var × Place.TL) × List (Var × Place.TL) × Nat) cj =>
    if vs.contains cj.2 then (st.1 ++ [(st.2.2.2, .stated (.const ``lcVoid) cj.1)], st.2.1, st.2.2.1, st.2.2.2 + 1)
    else match st.2.2.1 with
      | (x, t) :: r =>
        let t := t.relay cj.1
        let p := (x, { t with facts := { t.facts with nat := false, range := false } })
        (st.1 ++ [p], st.2.1 ++ [p], r, st.2.2.2)
      | [] => st) ([], [], dparams, nv)

def Att.cloEntry (a : Att) (used : HashSet Lean.Name) (item : (Lean.Name × Nat) × (Lean.Name × List Ty)) :
    Except Error (Option (Decl × List Remark)) :=
  let g := item.1.1
  let k := item.1.2
  let e := item.2.1
  let cps := item.2.2
  if !used.contains e then pure none else
  match a.cloTarget g cps.length k with
  | none => pure none
  | some tq =>
    match a.p.decl? tq.1 with
    | none => pure none
    | some d => do
      let st := cloParams (a.voids g) cps d.params (d.params.foldl (fun m (x, _) => max m x) 0 + 1)
      let rt := (Boundary.Site.cloLeanEntry false).lay d.ret.lay
      let body ← runEntry (a.entryCtx e rt (st.1.map (·.1))) st.1 st.2.2.2
        (entryBody (a.workers.getD tq.1 tq.1) 0 [] (st.2.1.map (·.1)) [] (newSig d).1 (.call (a.workers.getD tq.1 tq.1)) (newSig d).2 d.ret.key)
      pure (some ({ name := e, made := (g, .clo k) :: a.madeOf g, formals := st.1.map Decl.Param.plain, ret := d.ret.relay rt, body, internal := true },
        a.convRemarks e .closureEntry (seenOf (a.entryCtx e rt (st.1.map (·.1))) st.1 body false)))

def dedupSites : HashSet (Lean.Name × Nat) → List (Lean.Name × Nat × Nat) → List (Lean.Name × Nat × Nat)
  | _, [] => []
  | made, s :: r =>
    if !flatEntryArity s.2.1 || made.contains (s.1, s.2.2) then dedupSites made r else s :: dedupSites (made.insert (s.1, s.2.2)) r

def flatParams (slots : List (Option Place.TL)) (k cv : Nat) (rk : Ty.Lean) :
    List (Var × Place.TL) × List Var :=
  let rest := (slots.drop k).zipIdx.map fun (arg, i) =>
    let t : Place.TL := match arg with
      | some t => { t with facts := { t.facts with nat := false, range := false } }
      | none => .stated (.const ``lcVoid) .obj
    (cv + 1 + i, t)
  let key := Ty.Lean.arrows (rest.map (·.2.key)) rk
  ((cv, { key, ty := .closure, lay := .obj }) :: rest,
    ((slots.drop k).zip rest).filterMap fun (arg, x, _) => arg.map fun _ => x)

def heldParams (slots : List (Option Place.TL)) (tys : List Ty) : List (Nat × Ty × Ty.Lean) :=
  (slots.zip tys).zipIdx.filterMap fun ((arg, t), i) => arg.map fun a => (i, t, a.key)

def Att.flatEntry (a : Att) (site : Lean.Name × Nat × Nat) : Except Error (Option (Decl × (List Remark × Nat))) :=
  let tg := site.1
  let n := site.2.1
  let k := site.2.2
  let note (fe : Lean.Name) (cx : Ctx) (ps : List (Var × Place.TL)) (body : Code) : List Remark := a.convRemarks fe .flatEntry (seenOf cx ps body false)
  let fe := flatEntryName tg k
  let feMade := (tg, Made.flat k) :: a.madeOf tg
  if !a.sigs.contains tg && (a.cloEntryOf tg).isNone then
    match a.exts[tg]? with
    | none => pure none
    | some e =>
      if !((e.kind matches .standard _ | .inline _ | .lean _ | .hpl ..) && e.params.length == n) then pure none else do
        let (ps, ret) ← extClosureSignature e
        let slots := ps.map some
        let (params, rest) := flatParams slots k 0 ret.key
        let held := heldParams slots (List.replicate k ((Boundary.Site.papArg false).lay .obj))
        let cx := a.entryCtx fe ret.lay (params.map (·.1))
        let body ← runEntry cx params params.length (entryBody tg 0 held [] rest (ps.map (·.lay)) (.prim tg) ret.lay ret.key)
        pure (some ({ name := fe, made := feMade, formals := params.map Decl.Param.plain, ret, body, internal := true }, (note fe cx params body, k)))
  else
    let info : Option (Lean.Name × List Ty × List Nat) := match a.cloEntryOf tg with
      | some (g, k') => if k' != k then none else (a.cloEntries[(g, k)]?).map fun (_, cps) => (g, cps.take k, a.voids g)
      | none => if a.refined.contains tg then none else some (tg, List.replicate k ((Boundary.Site.papArg false).lay .obj), [])
    match info with
    | none => pure none
    | some ghv =>
      let tgt : Option (Lean.Name × List Ty) := if (a.cloEntryOf tg).isSome then a.cloTarget ghv.1 n k else
        match a.sigs[ghv.1]? with
        | some (ps, _) => if ps.length == n then some (ghv.1, ps) else none
        | none => none
      match tgt with
      | none => pure none
      | some tq =>
        match a.p.decl? tq.1 with
        | none => pure none
        | some d =>
          if !((newSig d).1.length + ghv.2.2.length == n && ghv.2.1.length == k && ghv.2.1.all (·.isObj)) then pure none else do
            let cv := (d.params.foldl (fun m (x, _) => max m x) 0) + 1
            let eh := a.entryHints[d.name]?
            let ps := (newParams d (newSig d).1).map fun (x, t) =>
              match (t.want, eh.bind (·.1.lookup x)) with
              | (none, some h) => (x, t.relay h)
              | _ => (x, t)
            let eret := match (d.ret.want, eh.bind (·.2)) with
              | (none, some h) => h
              | _ => (newSig d).2
            let slots := voidSlots ghv.2.2 n (ps.map (·.2))
            unless slots.countP Option.isSome == ps.length do throw (.check s!"leaner: unbox: invalid void positions for closure `{tg}`")
            let (params, args) := flatParams slots k cv d.ret.key
            let held := heldParams slots ghv.2.1
            let fn := a.workers.getD tq.1 tq.1
            let body ← runEntry (a.entryCtx fe eret (params.map (·.1))) params (cv + params.length)
              (entryBody fn cv held args [] (newSig d).1 (.call fn) (newSig d).2 d.ret.key)
            pure (some ({ name := fe, made := feMade, formals := params.map Decl.Param.plain, ret := d.ret.relay eret, body, internal := true }, (note fe (a.entryCtx fe eret (params.map (·.1))) params body, k)))

structure AttTabs where
  size : Nat := 0
  keys : HashMap Lean.Name ((List Ty.Lean × Ty.Lean) × List Nat) := {}
  sigs : HashMap Lean.Name (List Ty × Ty) := {}
  sigOf : Array (List Ty × Ty) := #[]
  workers : HashMap Lean.Name Lean.Name := {}
  refined : Std.HashSet Lean.Name := {}
  onces : Std.HashSet Lean.Name := {}
  voidsM : HashMap Lean.Name (List Nat) := {}
  bb : HashMap (Lean.Name × Made) Lean.Name := {}
  refinedBy : HashMap Lean.Name (List Lean.Name) := {}
  sites : Array (List (Lean.Name × Nat × Nat)) := #[]
  bag : HashMap Lean.Name (List ((Nat × Nat) × Nat)) := {}
  cloEntries : HashMap (Lean.Name × Nat) (Lean.Name × List Ty) := {}
  cloKeys : HashMap Lean.Name (List Nat) := {}

def AttTabs.cloTarget (t : AttTabs) (g : Lean.Name) (n k : Nat) : Option (Lean.Name × List Ty) := do
  let flatObj (t : Ty) : Bool := (Boundary.Site.cloLeanEntry true).lay t != .obj
  let (ps, _) ← t.sigs[g]?
  let (c, qs) := match (t.bb[(g, Made.refined)]?).bind fun c => (t.sigs[c]?).map (c, ·) with
    | some (c, qs, _) => if qs.length == ps.length && (qs.zip ps).all (fun (q, p) => flatObj q || q == p) then (c, qs) else (g, ps)
    | none => (g, ps)
  if t.refined.contains g then
    if qs.length + (t.voidsM.getD g []).length == n then some (c, qs) else none
  else if qs.length == n && (qs.take k).any flatObj then some (c, qs) else none

def AttTabs.voids (t : AttTabs) (g : Lean.Name) : List Nat := if t.refined.contains g then t.voidsM.getD g [] else []

def AttTabs.entryOf (t : AttTabs) (g : Lean.Name) (n k : Nat) : Option (Lean.Name × List Ty) :=
  (t.cloTarget g n k).map fun (_, qs) =>
    let ts := (qs.take k).map (Boundary.Site.cloLeanEntry true).lay ++ (qs.drop k).map (Boundary.Site.cloLeanEntry false).lay
    let vs := t.voids g
    (cloEntryName g k, (voidSlots vs (ts.length + vs.length) ts).map (·.getD ((Boundary.Site.cloLeanEntry false).lay .obj)))

def AttTabs.update (t : AttTabs) (ds : Array Decl) (dirty : Array Nat) (vis : Lean.Name → Bool)
    (sites : Nat → List (Lean.Name × Nat × Nat)) : AttTabs × Array Lean.Name × Array (Lean.Name × Nat) := Id.run do
  let mut t := t
  let mut ch : Array Lean.Name := #[]
  let mut cloG : Std.HashSet Lean.Name := {}
  for i in dirty do
    let some d := ds[i]? | continue
    let keys := (d.keySig, d.voids)
    if t.keys[d.name]? != some keys then
      t := { t with keys := t.keys.insert d.name keys }
      if i < t.size then ch := ch.push d.name
    if i ≥ t.size then
      if d.refinedEntry then t := { t with refined := t.refined.insert d.name }
      if d.once then t := { t with onces := t.onces.insert d.name }
      unless d.voids.isEmpty do t := { t with voidsM := t.voidsM.insert d.name d.voids }
      if let (b, m) :: _ := d.made then
        if m == Made.refined then
          let refinedBy := match t.bb[(b, m)]? with
            | some o => t.refinedBy.insert o ((t.refinedBy.getD o []).erase b)
            | none => t.refinedBy
          t := { t with refinedBy := refinedBy.insert d.name (b :: (refinedBy.getD d.name []).erase b) }
          cloG := cloG.insert b
        t := { t with bb := t.bb.insert (b, m) d.name }
      ch := ch.push d.name
      cloG := cloG.insert d.name
      t := { t with size := i + 1, sigOf := t.sigOf.push (newSig d), sites := t.sites.push [] }
      t := { t with sigs := t.sigs.insert d.name (newSig d) }
      cloG := (t.refinedBy.getD d.name []).foldl (·.insert ·) cloG
    else
      let sg := newSig d
      unless sameSig (some sg) (t.sigOf[i]?) do
        t := { t with sigs := t.sigs.insert d.name sg, sigOf := t.sigOf.set! i sg }
        ch := ch.push d.name
        cloG := (t.refinedBy.getD d.name []).foldl (·.insert ·) (cloG.insert d.name)
    let w := ((newSig d).1 != d.formals.map (·.tl.lay) || (newSig d).2 != d.ret.lay) && vis d.name
    if w != t.workers.contains d.name then
      t := { t with workers := if w then t.workers.insert d.name (Made.hpl.name d.name) else t.workers.erase d.name }
      ch := ch.push d.name
    let ss := sites i
    let old := t.sites[i]!
    if ss != old then
      let bag := old.foldl (fun b (g, n, k) => bagAt false b g (n, k)) t.bag
      let bag := ss.foldl (fun b (g, n, k) => bagAt true b g (n, k)) bag
      cloG := ss.foldl (fun s q => s.insert q.1) (old.foldl (fun s q => s.insert q.1) cloG)
      t := { t with bag, sites := t.sites.set! i ss }
  let mut dClo : Array (Lean.Name × Nat) := #[]
  for g in cloG do
    let bag := t.bag.getD g []
    let ks : List Nat := bag.foldl (fun ks ((_, k), _) => if ks.contains k then ks else k :: ks) []
    let old : List Nat := t.cloKeys.getD g []
    let mut now : List Nat := []
    for k in old ++ ks.filter (!old.contains ·) do
      let v := (bag.find? fun ((n, k'), _) => k' == k && (t.cloTarget g n k).isSome).bind fun ((n, _), _) => t.entryOf g n k
      if v.isSome then now := k :: now
      if t.cloEntries[(g, k)]? != v then
        dClo := dClo.push (g, k)
        t := { t with cloEntries := match v with | some e => t.cloEntries.insert (g, k) e | none => t.cloEntries.erase (g, k) }
    t := { t with cloKeys := if now.isEmpty then t.cloKeys.erase g else t.cloKeys.insert g now }
  return (t, ch, dClo)

def mandatorySigs (p : Program) (flatFns : HashSet Lean.Name) (sigs : HashMap Lean.Name (List Ty × Ty))
    (drop : Ty → Bool) (par : Decl → Bool) :
    HashMap Lean.Name (List Ty × Ty) := Id.run do
  if flatFns.isEmpty then return {}
  let candidates := p.decls.filter fun d => flatFns.contains d.name
  let mut flat := candidates.foldl (init := ({} : HashMap Lean.Name (List Ty × Ty))) fun m d =>
    if par d then m.insert d.name (sigs.getD d.name (newSig d)) else m
  let wrappers := candidates.filter (!flat.contains ·.name)
  for _ in [0:wrappers.foldl (fun n d => n + d.formals.length + 1) 1] do
    let mut changed := false
    for d in wrappers do
      let sites : HashMap Var FlatSignature := (Code.nodes d.body).foldl (init := {}) fun m n => match n with
        | .let z _ _ (.call g _) _ => if g == d.name then m else match flat[g]? with
          | some sg => m.insert z (g, sg)
          | none => m
        | _ => catchall% m
      if sites.isEmpty then continue
      let keys := d.keyMap
      let (ps, t) := sigs.getD d.name (newSig d)
      let pinned (x : Var) (u : Ty) (ret : Bool) :=
        (keys[x]?).any fun key => (pinnedValue? (sites[·]?) key u keys x none d.body ret).isSome
      let args := (d.params.zip ps).map fun ((x, _), u) => if drop u && pinned x u false then u else .obj
      let rets := (Code.nodes d.body).filterMap fun
        | .ret y => some y
        | _ => catchall% none
      let result := if drop t && !rets.isEmpty && rets.all (fun y => y.cast.isNone && pinned y.var t true) then t else .obj
      if result == .obj && args.all (· == .obj) then continue
      unless flat[d.name]? == some (args, result) do
        flat := flat.insert d.name (args, result)
        changed := true
    unless changed do break
  return flat

def Att.ofTabs (t : AttTabs) (p : Program) (word : Nat) (flatFns : HashSet Lean.Name)
    (exts : HashMap Lean.Name ExtFn) (adts : HashMap Ty.Key AdtInfo) (held : Ty.Held)
    (ly : HashSet Lean.Name × HashMap Lean.Name (HashSet Lean.Name)) (sigs : HashMap Lean.Name (List Ty × Ty))
    (entryHints : HashMap Lean.Name (List (Var × Ty) × Option Ty)) : Att :=
  let declared := Fresh.madeOf p.decls
  let mades := t.cloEntries.fold (init := declared) fun m (g, k) (e, _) =>
    m.insertIfNew e ((g, .clo k) :: declared.getD g [])
  { p, word, mades, datas := p.datas, keys := t.keys, flatFns, flatSigs := mandatorySigs p flatFns sigs (fun t => deepTy adts t && !(!p.unboxed.isEmpty && t.holdsStructIn held p.unboxed)) (fun d => (Par.kind? d).isSome), exts, adts, shaped := Ty.leanShaped adts, held, sigs, workers := t.workers, refined := t.refined, cloEntries := t.cloEntries,
    loops := ly.1, entry := ly.2, onces := t.onces, cloTarget := t.cloTarget, entryHints, voids := t.voids }

def attemptEnvBy (p : Program) (word : Nat) (leanVisible : Lean.Name → Bool)
    (flatFns : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (adts : HashMap Ty.Key AdtInfo) (held : Ty.Held)
    (sites : Decl → List (Lean.Name × Nat × Nat)) (ly : HashSet Lean.Name × HashMap Lean.Name (HashSet Lean.Name))
    (sigs : HashMap Lean.Name (List Ty × Ty)) (entryHints : HashMap Lean.Name (List (Var × Ty) × Option Ty) := {}) : Att :=
  let ds := p.decls.toArray
  let t := (AttTabs.update {} ds (List.range ds.size).toArray leanVisible fun i => (ds[i]?.map sites).getD []).1
  let cloEntries : HashMap (Lean.Name × Nat) (Lean.Name × List Ty) := p.decls.foldl (init := {}) fun m d =>
    (sites d).foldl (init := m) fun m (g, n, k) => match t.entryOf g n k with
      | some e => m.insert (g, k) e
      | none => m
  let inv : HashMap Lean.Name Lean.Name := t.workers.fold (init := {}) fun m f w => m.insert w f
  let madeEntries : HashMap Lean.Name Nat := p.decls.foldl (init := {}) fun m d =>
    match d.made with
    | (_, .clo k) :: _ => m.insert d.name k
    | _ => m
  let entries : HashMap Lean.Name Nat := cloEntries.fold (init := madeEntries) fun m (_, k) (e, _) => m.insert e k
  let declared (n : Lean.Name) (pos : Option Nat) : Option (Ty.Lean × Ty) := do
    let o := (inv[n]?).getD n
    let ((ks, kr), _) ← t.keys[o]?
    let (ps, r) ← sigs[o]?
    match pos with
    | some i => return (← ks[i]?, ← ps[i]?)
    | none => return (kr, r)
  let siteTab : Boundary.Sigs :=
    { visible := fun f => t.workers.contains f || !(t.refinedBy.getD f []).isEmpty, callbacks := p.callbacks.foldl (fun s c => s.insert c.fn) {}, entry := (entries[·]?), declared }
  { Att.ofTabs { t with cloEntries } p word flatFns exts adts held ly sigs entryHints with sites := siteTab }

def attemptEnv (p : Program) (word : Nat) (leanVisible : Lean.Name → Bool)
    (flatFns : HashSet Lean.Name) (entryHints : HashMap Lean.Name (List (Var × Ty) × Option Ty) := {}) : Att :=
  let adts := p.adtMap
  attemptEnvBy p word leanVisible flatFns p.extMap
    adts (Ty.heldStructs adts) (fun d => papSites d.body) (loopy p)
    (p.decls.foldl (fun m d => m.insert d.name (newSig d)) {}) entryHints

def Att.run (a : Att) (flat : Bool) : Except Error (Program × List Remark) := do
    let parts ← a.p.decls.mapM a.declStep
    let dn := (parts.flatMap (·.1), parts.flatMap (·.2))
    let used : HashSet Lean.Name := dn.1.foldl (fun s d => (papSites d.body).foldl (·.insert ·.1) s) {}
    let es ← collect (a.cloEntry used) a.cloEntries.toList
    let decls := dn.1 ++ es.map (·.1)
    let fs ← if flat then collect a.flatEntry (dedupSites {} (decls.flatMap fun d => papSites d.body ++ staticClos d.body)) else pure []
    match (a.p.withDecls (decls ++ fs.map (·.1))).checked with
    | .error why => throw (.other s!"internal: unbox: {why}")
    | .ok q => pure (q, dn.2 ++ es.flatMap (·.2) ++ fs.flatMap (·.2.1))

def attempt (p : Program) (word : Nat) (leanVisible : Lean.Name → Bool) (flat := false)
    (flatFns : HashSet Lean.Name := {}) (entryHints : HashMap Lean.Name (List (Var × Ty) × Option Ty) := {})
    (want : Ty.Lean → Option Ty := fun _ => none) :
    Except Error (Program × List Remark) :=
  ({ attemptEnv p word leanVisible flatFns entryHints with want }).run flat

end Hpl.Unbox
