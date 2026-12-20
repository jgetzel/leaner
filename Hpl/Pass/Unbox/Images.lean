module

public import Hpl.Pass.Lower
public import Hpl.Pass.PassTypes
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Unbox.Apply
import Hpl.Pass.Unbox.Const
import Hpl.Pass.Unbox.Code
import Hpl.Front.CodeKit
import Hpl.Front.ExprView
import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Gear.Graph

namespace Hpl.Unbox.Images

open Std

abbrev Key := Ty.Lean × Bool

inductive Step where
  | convert (t : Ty)
  | arrow (arg result : Ty.Lean)
  | array (elem : Ty.Lean)
  | cells (ctors : List (List (Slot × Key)))

def objectFields (ctors : List (List (Slot × α))) : List α :=
  ctors.flatMap fun fs => fs.filterMap fun (s, f) => if s matches .obj _ then some f else none

def Step.children (k : Key) : Step → List Key
  | .convert _ => [(k.1, false)]
  | .arrow a b => [(a, true), (b, true)]
  | .array e => [(e, true)]
  | .cells cs => objectFields cs

inductive Source where
  | arrow (arg result : Ty.Lean)
  | array (elem : Ty.Lean)
  | cells (ctors : List (List (Slot × Ty.Lean)))

private def arrow? : Ty.Lean → Option (Ty.Lean × Ty.Lean)
  | .mdata _ k => arrow? k
  | .arrow a b => some (a, b)
  | _ => none

def Source.of (data : Ty.Datas) (k : Ty.Lean) : Source := Id.run do
  if let some (a, b) := arrow? k then return .arrow a b
  if let some e := k.elem? then return .array e
  if k.spine?.any (fun (h, _) => Boundary.leanOnly.contains h) then return .cells []
  return .cells ((data.ctors? k).getD [])

def Source.children : Source → List Ty.Lean
  | .arrow a b => [a, b]
  | .array e => [e]
  | .cells cs => objectFields cs

structure Ctx where
  table : Lower.Table
  data : Ty.Datas
  adts : HashMap Ty.Key AdtInfo
  shaped : HashSet Ty.Key

def Ctx.step (cx : Ctx) (k : Key) (source : Source) : Step := Id.run do
  let (key, slot) := k
  let t := (cx.table.canon key).getD .obj
  if slot && t.keptInSlot && Ty.leg cx.shaped false t != .keep then return .convert t
  match source with
  | .arrow a b => return .arrow a b
  | .array e => return .array e
  | .cells ctors =>
    let all := Ty.leg cx.shaped slot t == .slotBox
    return .cells <| ctors.zipIdx.map fun (fs, c) =>
      let r := match t with
        | .struct _ r => some r
        | .sum n => cx.adts[n]?.bind (·.ctors[c]?)
        | _ => catchall% none
      fs.map fun (s, fk) =>
        let stored := all && r.any fun r => (r.fields.lookup s).any (· != .obj)
        (s, fk, stored || cx.data.paramAt key (some c) s)

abbrev Steps := HashMap Key Step

abbrev Param := Lean.Name × Nat

inductive View where
  | param (i : Nat)
  | apply (d : Ty.Data) (args : List Ty.Lean)
  | parts (keys : List Key)

def view (data : Ty.Datas) (foreign : Bool) : Ty.Lean → View
  | .var i => .param i
  | .mdata _ t | .sized _ t => .parts [(t, false)]
  | .bounded _ t => .parts (if foreign then [(t, false)] else [])
  | .arrow a b => .parts [(a, true), (b, true)]
  | .nat _ | .other _ => .parts []
  | .app h _ as =>
    if Boundary.leanOnly.contains h then .parts (if foreign then as.map (·, true) else [])
    else if h == ``Array || h == Ty.productHead then .parts (as.map (·, true))
    else match data[h]?.filter (·.arity == as.length) with
      | some d => .apply d as
      | none => .parts (if foreign then as.map (·, true) else [])

abbrev Template := Lean.Name × Ty.Lean

def growingHeads (data : Ty.Datas) (foreign : Bool) : HashSet Lean.Name := Id.run do
  let mut graph : Gear.Graph Param := {}
  let mut nested : HashSet (Param × Param) := {}
  let mut exposed : HashSet Param := {}
  let mut waiting : HashMap Param (List Template) := {}
  let mut todo := data.fold (init := []) fun ts h d =>
    if d.arity == 0 then ts else (objectFields d.ctors).map (h, ·) ++ ts
  while let (h, f) :: rest := todo do
    todo := rest
    if !f.openVar then continue
    match view data foreign f with
    | .param i =>
      let p := (h, i)
      if exposed.contains p then continue
      exposed := exposed.insert p
      todo := waiting.getD p [] ++ todo
      waiting := waiting.erase p
    | .parts ks => todo := ks.map (h, ·.1) ++ todo
    | .apply d args =>
      for (a, j) in args.zipIdx do
        if !a.openVar then continue
        let dst := (d.head, j)
        for i in a.varsTo [] do
          let src := (h, i)
          graph := graph.insert src (dst :: graph.getD src [])
          unless a matches .var _ do nested := nested.insert (src, dst)
        if exposed.contains dst then todo := (h, a) :: todo
        else waiting := waiting.insert dst ((h, a) :: waiting.getD dst [])
  if nested.isEmpty then return {}
  let mut growing : HashSet Lean.Name := {}
  for comp in graph.sccs graph.keys do
    let members := HashSet.ofList comp
    if comp.any fun p => (graph.getD p []).any fun q => members.contains q && nested.contains (p, q) then
      for (h, _) in comp do growing := growing.insert h
  return growing

public structure Foreign where
  data : Ty.Datas
  growing : HashSet Lean.Name

public def Foreign.of (data : Ty.Datas) : Foreign := ⟨data, growingHeads data true⟩

public def Foreign.slots (cx : Foreign) (slot : Bool) (root : Ty.Lean) : Except Lean.Name (List Ty.Lean) := do
  let mut seen : HashSet Key := {}
  let mut slots := #[]
  let mut todo := [(root, slot)]
  while let k :: rest := todo do
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k
    if let .mdata _ inner := k.1 then
      todo := (inner, k.2) :: todo
      continue
    if k.1.opaqueKey || k.2 && !(k.1 matches .arrow ..) then slots := slots.push k.1
    match view cx.data true k.1 with
    | .param _ => pure ()
    | .parts ks => todo := ks ++ todo
    | .apply d args =>
      if cx.growing.contains d.head then throw d.head
      todo := (objectFields d.ctors).map (fun f => (f.inst args, f.isParam)) ++ todo
  return slots.toList

abbrev Sources := HashMap Ty.Lean Source

def sources (data : Ty.Datas) (roots : List Key) : Except Error Sources := do
  let growing := growingHeads data false
  let mut seen : Sources := {}
  let mut todo := roots.map Prod.fst
  while let k :: ks := todo do
    todo := ks
    if seen.contains k then continue
    if let some (h, args) := k.spine? then
      if growing.contains h && data[h]?.any (·.arity == args.length) then
        throw (.other s!"unbox: recursive Lean boundary type `{h}` nests its own arguments without bound")
    let source := Source.of data k
    todo := source.children ++ todo
    seen := seen.insert k source
  return seen

def visit (cx : Ctx) (sources : Sources) (roots : List Key) : Except Error Steps := do
  let mut seen : Steps := {}
  let mut todo := roots
  while let k :: ks := todo do
    todo := ks
    if seen.contains k then continue
    let some source := sources[k.1]? | throw (.other s!"unbox: missing boundary type `{k.1}`")
    let step := cx.step k source
    todo := step.children k ++ todo
    seen := seen.insert k step
  return seen

def dependents (ss : Steps) (roots : List Key) : HashSet Key :=
  let graph := ss.fold (fun g k s => g.insert k (s.children k)) ({} : Gear.Graph Key)
  (graph.transposeOn graph.keys).reach roots

def changed (ss : Steps) : HashSet Key :=
  dependents ss (ss.fold (fun ks k s => if s matches .convert _ then k :: ks else ks) [])

private def adaptsFields (needed : Key → Bool) (fs : List (Slot × Key)) : Bool :=
  fs.any fun (s, fk) => (s matches .obj _) && needed fk

private def preservesObject (data : Ty.Datas) (steps : Steps) (needed : HashSet Key)
    (src dst : Ty.Lean) : Bool := Id.run do
  if !needed.contains (dst, true) then return true
  let some ctors := data.ctors? src | return false
  let some (.cells arms) := steps[(dst, true)]? | return false
  return !ctors.isEmpty && ctors.length ≤ arms.length &&
    (arms.take ctors.length).all (!adaptsFields needed.contains ·)

private def castSlot? (table : Lower.Table) (exts : HashMap Lean.Name ExtFn) (tls : HashMap Var Place.TL)
    (t : Place.TL) (e : Expr) : Option ((Ty.Lean × Ty.Lean) × Nat × Operand) := do
  let .prim f xs := e | none
  let ext ← exts[f]?
  guard (ext.aop?.isSome && ext.ret == .obj && t.lay == .obj && t.want.isNone)
  let (ps, r) ← ext.keys
  let slot@(.var _) ← r.elem? | none
  let elem ← t.key.elem?
  guard (elem.explicit && !elem.hasVar && !elem.anyHead && table.canon elem == some .obj)
  let i ← ps.idxOf? slot
  let param ← ext.params[i]?
  guard (param.poly && !param.erased && param.ty == .obj)
  let a ← xs[i]?
  let src ← tls[a.var]?
  guard (src.lay == .obj && src.key.explicit && !src.key.hasVar && !src.key.anyHead && (src.key.mergeEvidence? elem).isNone)
  return ((src.key, elem), i, a)

private def objectWrite? (exts : HashMap Lean.Name ExtFn) (tls : HashMap Var Place.TL)
    (node : Code) : Option (Var × Var) := do
  let .let _ t false (.prim f xs) _ := node | none
  let ext ← exts[f]?
  let some (.arr .arr op) := ext.standardOp? | none
  guard ((op matches .set | .set! | .uset) && ext.aop? == some op && !ext.foreign && ext.copy.isNone)
  guard (ext.ret == .obj && ext.voids.isEmpty && xs.all (·.cast.isNone))
  let (ps, r) ← ext.keys
  guard (xs.length == ext.params.length && ps.length == xs.length)
  let slot@(.var _) ← r.elem? | none
  let [((a, pa), ka), ((i, pi), ki), ((_, pv), kv)] :=
    ((xs.zip ext.params).zip ps).filter (!·.1.2.erased) | none
  guard (ka == r && kv == slot && pa.ty == .obj && pv.ty == .obj && pv.poly)
  let ti ← tls[i.var]?
  guard (ti.key == ki && ti.lay == pi.ty && pi.ty == (if op == .uset then .usize else .obj))
  let ta ← tls[a.var]?
  guard (ta.key == t.key && ta.lay == .obj && t.lay == .obj && ta.want.isNone && t.want.isNone)
  return (a.var, i.var)

private def writeCounts (exts : HashMap Lean.Name ExtFn) (tls : HashMap Var Place.TL)
    (c : Code) : HashMap Var Nat × HashMap (Var × Var) Nat :=
  c.fold (fun (uses, writes) n =>
    let writes := match objectWrite? exts tls n with
      | some k => writes.insert k (writes.getD k 0 + 1)
      | none => writes
    (n.countStep uses, writes)) ({}, {})

public def castSlots (table : Lower.Table) (p : Program) : Except Error Program := do
  if p.casts.isEmpty then return p
  let unsafeFns := HashSet.ofList p.casts
  let exts := p.extMap
  let mut objects := #[]
  let mut edited := false
  let mut decls := #[]
  for d in p.decls do
    unless unsafeFns.contains d.name || d.made.any (unsafeFns.contains ·.1) do
      decls := decls.push d
      continue
    let tls := d.tlMap
    let counts := Thunk.mk fun _ => writeCounts exts tls d.body
    let mut slots : HashMap Var (Nat × Operand) := {}
    let mut aliases : Gear.Graph Var := {}
    for node in d.body.nodes do
      let .let x t _ e _ := node | continue
      if let .var v := e then
        aliases := aliases.insert x [v.var]
        continue
      let some (pair, i, a) := castSlot? table exts tls t e | continue
      slots := slots.insert x (i, a)
      if let some (_, index) := objectWrite? exts tls node then
        let (uses, writes) := counts.get
        if writes.getD (x, index) 0 == uses.getD x 0 then continue
      objects := objects.push pair
    if slots.isEmpty then
      decls := decls.push d
      continue
    edited := true
    let boxed := aliases.reach (slots.toList.map fun (_, _, v) => v.var)
    let base := d.firstVar
    let body := d.body.map { bind := fun x t ct e k =>
      let t := if boxed.contains x then t.setHint none else t
      match slots[x]? with
      | some (i, a) =>
        let y := base + x
        .let y .internal true (.var { a with cast := some .any })
          (.let x t ct (e.mapOpsIdx fun j v => if i == j then .of y else v) k)
      | none => .let x t ct e k }
    decls := decls.push { d with body }
  if !edited then return p
  let p := p.withDecls decls.toList
  if objects.isEmpty then return p
  let roots := (objects.toList.map fun pair => (pair.2, true)).eraseDups
  let data := p.datas
  let srcs ← sources data roots
  let table := table.extend srcs.keys
  let adts := adtMap (table.adts p)
  let steps ← visit { table, data, adts, shaped := Ty.leanShaped adts } srcs roots
  let needed := changed steps
  for (src, dst) in objects do
    unless preservesObject data steps needed src dst do
      throw (.other s!"unbox: storing {src} in a slot for {dst} would inspect the cast payload")
  return p

abbrev Names := HashMap Key Lean.Name

def nameMap (ks : List Key) (enter : Bool) (used : HashSet Lean.Name) : Names × HashSet Lean.Name :=
  ks.foldl (fun (m, u) k =>
    let base := if enter then `_hpl_from_lean else `_hpl_to_lean
    let (n, u) := Gear.Fresh.take u (.num base (hash k).toNat)
    (m.insert k n, u)) ({}, used)

abbrev Build := StateM Nat

def newVar : Build Var := modifyGet fun n => (n, n + 1)

def call (names : Names) (k : Key) (v : Operand) : Build (List (Var × Place.TL × Expr) × Operand) := do
  let some n := names[k]? | return ([], v)
  let y ← newVar
  return ([(y, .stated k.1 .obj, .call n [v])], .of y)

def cells (names : Names) (key : Ty.Lean) (ctors : List (List (Slot × Key))) : Build Code := do
  let alts ← ctors.zipIdx.mapM fun (fs, c) => do
    unless adaptsFields names.contains fs do return (c, Code.ret 0)
    let hdr := (Layout.leanRec c (fs.map fun (s, _) => (s, s.ty))).leanHdr
    let mut pre := #[]
    let mut args := #[]
    for (s, fk) in fs do
      let x ← newVar
      pre := pre.push (x, Place.TL.stated fk.1 s.ty, Expr.proj s 0)
      let (ls, y) ← if s matches .obj _ then call names fk (.of x) else pure ([], .of x)
      pre := pre ++ ls.toArray
      args := args.push (s, y)
    let y ← newVar
    return (c, Code.wrapPlainArr pre (.let y (.stated key .obj) false (.ctor c hdr.objs hdr.usize hdr.ssize args.toList) (.ret (.of y))))
  match alts with
  | [(_, c)] => return c
  | _ => return .cases 0 alts none

def array (key elem : Ty.Lean) (f : Lean.Name) : Code :=
  let arr := Place.TL.stated key (.arr .obj)
  let el := Place.TL.stated elem .obj
  let done := Code.let 12 (.stated key .obj) false (.conv { src := .arr .obj, dst := .obj, slot := true } 5) (.ret 12)
  let more := Code.let 8 el false (.op (.arr .uget .obj) [5, 6]) <|
    .let 9 el false (.call f [8]) <|
    .let 10 arr false (.op (.arr .uset .obj) [5, 6, 9]) <|
    .let 11 .usize false (.arith .add 6 4) (.jmp 0 [10, 11])
  .let 1 arr false (.conv { src := .obj, dst := .arr .obj, slot := true } 0) <|
  .let 2 .usize false (.op (.arr .usize .obj) [1]) <|
  .let 3 .usize false (.lit (.int .usize 0)) <|
  .let 4 .usize false (.lit (.int .usize 1)) <|
  .jp 0 [(5, arr), (6, .usize)] {}
    (.let 7 .bool false (.arith .lt 6 2) (.cases 7 [(0, done), (1, more)] none))
    (.jmp 0 [1, 3])

def convert (names : Names) (enter : Bool) (key : Ty.Lean) (t : Ty) : Build Code := do
  let (pre, x) ← if enter then call names (key, false) 0 else pure ([], 0)
  let y ← newVar
  let z ← newVar
  let (post, r) ← if enter then pure ([], Operand.of z) else call names (key, false) (.of z)
  return Code.wrapPlain pre <|
    .let y (.stated key t) false (.conv { src := .obj, dst := t, slot := !enter } x) <|
    .let z (.stated key .obj) false (.conv { src := t, dst := .obj, slot := enter } (.of y)) <|
    Code.wrapPlain post (.ret r)

abbrev Entries := HashMap Ty.Lean Lean.Name

def callback (name origin : Lean.Name) (key arg result : Ty.Lean) (incoming outgoing : Names) : Decl :=
  let fn := Place.TL.stated key .obj
  let a := Place.TL.stated arg .obj
  let b := Place.TL.stated result .obj
  let body : Build Code := do
    let (pre, x) ← call outgoing (arg, true) 1
    let y ← newVar
    let (post, r) ← call incoming (result, true) (.of y)
    return Code.wrapPlain pre (.let y b false (.ap 0 [x]) (Code.wrapPlain post (.ret r)))
  { name, made := [(origin, .conv)], internal := true, formals := [{ x := 0, tl := fn }, { x := 1, tl := a }],
    ret := b, body := (body.run 2).1 }

def callbacks (keys : List Key) (incoming outgoing : Names) (used : HashSet Lean.Name) :
    Except Error (Entries × List Decl × HashSet Lean.Name) := do
  let mut entries : Entries := {}
  let mut used := used
  let mut decls := #[]
  for k in keys do
    let some (a, b) := arrow? k.1 | continue
    if entries.contains k.1 then continue
    let some origin := incoming[k]? | throw (.other s!"unbox: no conversion for {k.1}")
    let (name, taken) := Gear.Fresh.take used (Made.pap.name origin)
    entries := entries.insert k.1 name
    used := taken
    decls := decls.push (callback name origin k.1 a b incoming outgoing)
  return (entries, decls.toList, used)

def helper (names : Names) (entries inverse : Entries) (enter : Bool) (k : Key) (name : Lean.Name) (step : Step) : Except Error Decl := do
  let key := if step matches .array _ then Ty.Lean.app ``Array [] [.anyTy] else k.1
  let tl := Place.TL.stated key .obj
  let body ← match step with
    | .convert t => pure ((convert names enter k.1 t).run 1).1
    | .arrow .. => do
      let some f := entries[key]? | throw (.other s!"unbox: no callback adapter for {key}")
      let some g := inverse[key]? | throw (.other s!"unbox: no inverse callback adapter for {key}")
      let wrap := Code.let 2 tl false (.pap f "" 2 [0]) (.ret 2)
      let unwrap := Code.let 3 tl false (.op (.clo (.get 0)) [0]) (.ret 3)
      pure (.let 1 .bool false (.op (.clo (.test (.decl g "" 2) 1)) [0]) (.cases 1 [(0, wrap), (1, unwrap)] none))
    | .array e => do
      let some f := names[(e, true)]? | throw (.other s!"unbox: no array element conversion for {e}")
      pure (array key e f)
    | .cells cs => pure ((cells names k.1 cs).run 1).1
  return { name, made := [(.anonymous, .conv)], internal := true, formals := [{ x := 0, tl }], ret := tl, body }

structure Sig where
  params : List (Option Ty.Lean) := []
  ret : Option Ty.Lean := none

def Sig.keys (s : Sig) : List Ty.Lean := s.ret.toList ++ s.params.filterMap id

def atSite (site : Option Boundary.Site) (t : Ty) (k : Ty.Lean) : Option Ty.Lean :=
  if t == .obj && k.explicit && (site.bind Boundary.requires matches some .lean) then some k else none

def declSig (e : Rep.Env) (d : Decl) : Sig :=
  let port (i : Option Nat) (t : Place.TL) := atSite (e.sigSite d.name i) t.lay t.key
  { params := d.params.zipIdx.map fun ((_, t), i) => port i t, ret := port none d.ret }

def extSig (e : ExtFn) : Sig := Id.run do
  let some (ps, r) := e.keys | return {}
  let params := (e.params.zip ps).zipIdx.map fun ((p, k), i) =>
    if p.erased then none else atSite (Boundary.extArgSite e i) p.ty k
  return { params, ret := atSite (Boundary.extResultSite e) e.ret r }

abbrev Sigs := HashMap Lean.Name Sig

def Sig.active (s : Sig) (ns : Names) : Sig :=
  let keep (k : Ty.Lean) := ns.contains (k, false)
  { params := s.params.map (·.filter keep), ret := s.ret.filter keep }

def arguments (ns : Names) (sig : Sig) (args : List Operand) (slot := false) : Build (List (Var × Place.TL × Expr) × List Operand) := do
  let pairs ← args.zipIdx.mapM fun (v, i) => do
    let some k := (sig.params[i]?).join | return ([], v)
    call ns (k, slot) v
  return (pairs.flatMap (·.1), pairs.map (·.2))

structure BakedImages where
  sources : HashSet Lean.Name := {}
  enter : Names := {}
  leave : Names := {}

def bakedImages (ds : List Decl) (steps : Steps) (keys : List Key) (enter leave : Names) (used : HashSet Lean.Name) :
    BakedImages × HashSet Lean.Name := Id.run do
  let arrows := keys.filter fun k => steps[k]? matches some (.arrow ..)
  if arrows.isEmpty then return ({}, used)
  let sources := HashSet.ofList (ds.filterMap fun d => if d.bakedClosures.isEmpty then none else some d.name)
  if sources.isEmpty then return ({}, used)
  let withCallbacks := dependents steps arrows
  let data := changed (steps.filter fun _ s => !(s matches .arrow ..))
  let mixed := keys.filter fun k => withCallbacks.contains k && data.contains k
  let prepare (ns : Names) (enter : Bool) (used : HashSet Lean.Name) :=
    let (extra, used) := nameMap mixed enter used
    let base := ns.filter fun k _ => !withCallbacks.contains k
    (extra.fold (fun m k n => m.insert k n) base, used)
  let (enter, used) := prepare enter true used
  let (leave, used) := prepare leave false used
  return (⟨sources, enter, leave⟩, used)

def rewrite (sigs : Sigs) (consts : HashSet Lean.Name) (enter leave : Names) (baked : BakedImages) (d : Decl) : Build Decl := do
  let flat := d.flatOf?.isSome
  let sig := sigs.getD d.name {}
  let (pre, vs) ← arguments enter sig (d.params.map fun (x, _) => .of x)
  let ren := (d.params.zip vs).map fun ((x, _), y) => (x, y.var)
  let body := if pre.isEmpty then d.body else d.body.mapVars (.uses fun x => (ren.lookup x).getD x)
  let hooks : Code.Hooks Build Unit := {
    «let» := fun _ x t ct e _ k => do
      let some (f, args, mk) := (match e with
        | .call f xs => some (f, xs, Expr.call f)
        | .prim f xs => some (f, xs, Expr.prim f)
        | _ => catchall% none) | return .let x t ct e (← k)
      let sig := if consts.contains f && t.lay == .obj then some { ret := some t.key } else sigs[f]?
      let some s := sig | return .let x t ct e (← k)
      let (before, args) ← arguments leave s args flat
      let results := if baked.sources.contains f then baked.enter else enter
      if let some h := s.ret.bind (fun key => results[(key, flat)]?) then
        let y ← newVar
        return Code.wrapPlain before (.let y t ct (mk args) (.let x t false (.call h [.of y]) (← k)))
      return Code.wrapPlain before (.let x t ct (mk args) (← k))
    ret := fun _ v => do
      let some key := sig.ret | return .ret v
      let results := if baked.sources.contains d.name then baked.leave else leave
      let (after, r) ← call results (key, false) v
      return Code.wrapPlain after (.ret r) }
  return { d with body := Code.wrapPlain pre (← body.rewriteM hooks.toRewrite ()) }

private def sameSlot (steps : Steps) (k : Ty.Lean) : Bool :=
  match steps[(k, true)]?, steps[(k, false)]? with
  | some (.convert _), _ => false
  | some a, some b => a.children (k, true) == b.children (k, false)
  | none, none => true
  | _, _ => false

private def slotWorker (table : Lower.Table) (steps : Steps) (entry worker : Decl) : Bool :=
  let fits (src dst : Place.TL) :=
    if dst.lay == .obj then src.lay == .obj && sameSlot steps dst.key
    else Ty.sameRep src.lay dst.lay || (table.canon dst.key).any (Ty.sameRep dst.lay)
  worker.internal && !worker.computedOnce && !entry.computedOnce && entry.voids == worker.voids &&
    entry.keySig == worker.keySig && fits entry.ret worker.ret &&
    (entry.params.zip worker.params).all fun ((_, src), (_, dst)) => fits src dst

def closure (env : Rep.Env) (enter leave : Names) (sig : Sig) (f name : Lean.Name) (arity : Nat)
    (worker : Option Decl) (fixedLean : Nat := 0) : Except Error Decl := do
  let (ps, ret, voids, mk, native) ← match worker <|> env.decls[f]?, env.exts[f]? with
    | some d, _ => pure (d.formals.map (·.tl), d.ret, d.voids, Expr.call d.name, worker.isSome)
    | none, some e => do
      let (ps, ret) ← extClosureSignature e
      pure (ps, ret, e.voids, Expr.prim f, e.kind matches .hpl ..)
    | none, none => throw (.other s!"unbox: missing closure target {f}")
  let sig := if native then {} else sig
  unless ps.length + voids.length == arity do throw (.other s!"unbox: wrong closure arity for {f}")
  let slots := (voidSlots voids arity ps).zipIdx
  let params := slots.map fun (t, i) => (i, Place.TL.stated ((t.map (·.key)).getD (.const ``lcVoid)) .obj)
  let mut args : Array Operand := #[]
  let mut pre := #[]
  for (t, i) in slots do
    let some t := t | continue
    let conv := if i < fixedLean then none else (sig.params[args.size]?).join.bind fun key => leave[(key, true)]?
    if t.lay == .obj && conv.isNone then args := args.push (.of i)
    else
      let y := arity + pre.size
      let e := match conv with
        | some h => Expr.call h [.of i]
        | none => Expr.conv { src := .obj, dst := t.lay, slot := native } (.of i)
      pre := pre.push (y, t, e)
      args := args.push (.of y)
  let r := arity + pre.size
  let result := Place.TL.stated ret.key .obj
  let after := match sig.ret.bind fun key => enter[(key, true)]? with
    | some h => Code.let (r + 1) result false (.call h [.of r]) (.ret (.of (r + 1)))
    | none => if ret.lay == .obj then .ret (.of r) else
        .let (r + 1) result false (.conv { src := ret.lay, dst := .obj, slot := native } (.of r)) (.ret (.of (r + 1)))
  return { name, internal := true, formals := params.map Decl.Param.plain, ret := result, made := [(f, .clo fixedLean)],
           body := Code.wrapPlainArr pre (.let r ret false (mk args.toList) after) }

abbrev Ren := HashMap Lean.Name Lean.Name

abbrev BakedEntries := HashMap (Lean.Name × Nat) Lean.Name

private structure BakedPool where
  objs : Array Baked.Obj := #[]
  refs : HashMap (Nat × Bool) Baked.Ref := {}

private def redirectBaked (entries : BakedEntries) (b : Baked) : Except Error Baked := do
  let rec visit (upper : Nat) (slot : Bool) (r : Baked.Ref) : StateT BakedPool (Except Error) Baked.Ref := do
    let .obj i := r | return r
    if _h : i < upper then
      if let some ref := (← get).refs[(i, slot)]? then return ref
      let some obj := b.objs[i]? | throw (.other "unbox: missing baked object")
      let obj : Baked.Obj ← match obj with
        | .clo f sym n fs => do
          let fs ← fs.mapM (visit i false)
          match if slot then entries[(f, fs.size)]? else none with
          | some g => pure (.clo g none n fs)
          | none => pure (.clo f sym n fs)
        | .ctor tag fs data => pure (.ctor tag (← fs.mapM (visit i slot)) data)
        | .arr fs => pure (.arr (← fs.mapM (visit i slot)))
        | .thunk v => pure (.thunk (← visit i slot v))
        | o => catchall% pure o
      modifyGet fun pool =>
        let shared : Option Baked.Ref := do
          let ref@(.obj j) ← pool.refs[(i, !slot)]? | none
          guard (pool.objs[j]? == some obj)
          return ref
        let ref := shared.getD (.obj pool.objs.size)
        let objs := if shared.isSome then pool.objs else pool.objs.push obj
        (ref, { objs, refs := pool.refs.insert (i, slot) ref })
    else throw (.other "unbox: out-of-order baked reference")
  termination_by upper
  decreasing_by all_goals exact _h
  let (root, pool) ← (visit b.objs.size true b.root).run {}
  return { root, objs := pool.objs }

private def constantRead : Expr → Option Lean.Name
  | .prim f [] | .call f [] => some f
  | _ => catchall% none

private def localReads (ds : List Decl) : HashSet Lean.Name :=
  ds.foldl (fun ns d => if d.baked.isSome then ns else d.body.fold (fun ns c => match c with
    | .let _ _ _ e _ => (constantRead e).elim ns (ns.insert ·)
    | _ => catchall% ns) ns) {}

def redirect (adapters flats reads : Ren) (d : Decl) : Decl :=
  let rename (role : Expr.NameRole) (f : Lean.Name) := match role with
    | .pap _ | .clo _ | .target => adapters.getD f (flats.getD f f)
    | .call | .prim => flats.getD f f
  let body := d.body.map { bind := fun x t ct e k =>
    match (constantRead e).bind (reads[·]?) with
    | some f => .let x t false (.call f []) k
    | none => .let x t ct (e.mapNames rename) k }
  let made := match d.made with
    | (g, .flat k) :: ms => (adapters.getD g g, Made.flat k) :: ms
    | ms => ms
  { d with body, name := flats.getD d.name d.name, made }

def adapt (env : Rep.Env) (sigs : Sigs) (enter leave : Names) (used : HashSet Lean.Name)
    (workers : HashMap Lean.Name Decl)
    (sites : List (Lean.Name × Nat × Nat)) (ds : List Decl) : Except Error (List Decl) := do
  let mut adapters : Ren := {}
  let mut used := used
  let mut extra := #[]
  for (f, n, _) in sites do
    if adapters.contains f then continue
    let s := sigs.getD f {}
    let direct := !env.decls.contains f && env.exts[f]?.any fun e => e.kind matches .standard _ | .inline _ | .hpl ..
    unless direct || s.keys.any (fun k => enter.contains (k, true)) do continue
    let (name, u) := Gear.Fresh.take used (.str f "_hpl_slot")
    extra := extra.push (← closure env enter leave s f name n workers[f]?)
    adapters := adapters.insert f name
    used := u
  if adapters.isEmpty then return ds
  let mut flats : Ren := {}
  for d in ds do
    let some (f, k) := d.flatOf? | continue
    let some a := adapters[f]? | continue
    let g := flatEntryName a k
    if used.contains g then throw (.other s!"unbox: duplicate flat closure name {g}")
    flats := flats.insert d.name g
    used := used.insert g
  let live := Thunk.mk fun _ => localReads ds
  let mut entries : BakedEntries := {}
  let mut reads : Ren := {}
  let mut decls := #[]
  for d in ds do
    let some b := d.baked | decls := decls.push d; continue
    let sites := b.closures.filter fun (f, _, _) => adapters.contains f
    let shared := d.global.isSome && !d.internal
    if sites.isEmpty || shared && !live.get.contains d.name then
      decls := decls.push d
      continue
    for (f, n, fixed) in sites do
      if entries.contains (f, fixed) then continue
      let some a := adapters[f]? | continue
      let some base := env.decls[f]? | throw (.other s!"unbox: missing baked target {f}")
      let s := sigs.getD f {}
      let args := (voidSlots base.voids n s.params).take fixed
      if args.any (fun t => t.join.any (fun k => enter.contains (k, true))) then
        let (name, u) := Gear.Fresh.take used (.num (.str f "_hpl_baked") fixed)
        extra := extra.push (← closure env enter leave s f name n none fixed)
        entries := entries.insert (f, fixed) name
        used := u
      else entries := entries.insert (f, fixed) a
    let image := { d with baked := some (← redirectBaked entries b) }
    if !shared then
      decls := decls.push image
    else
      let (name, u) := Gear.Fresh.take used (Made.data.name d.name)
      used := u
      reads := reads.insert d.name name
      decls := (decls.push d).push { image with name, internal := true, global := none, once := true, made := (d.name, .data) :: d.made }
  return decls.toList.map (redirect adapters flats reads) ++ extra.toList

public def forward (d worker : Decl) (name : Lean.Name) : List Decl :=
  let worker := { worker with name, internal := true, made := (d.name, .hpl) :: d.made }
  let r := d.firstVar
  let entry := Code.let r d.ret false (.call name (d.params.map fun (x, _) => .of x)) (.ret (.of r))
  [worker, { d with body := entry, shapes := d.shapes.filter fun (x, _) => d.formals.any (·.x == x) }]

def split (env : Rep.Env) (sigs : Sigs) (steps : Steps) (ds : List Decl) (used : HashSet Lean.Name) : List Decl × HashSet Lean.Name := Id.run do
  let mut workers : Ren := {}
  let mut used := used
  let existing := HashSet.ofList (ds.filterMap (·.madeAs .hpl))
  for d in ds do
    if !sigs.contains d.name || existing.contains d.name || env.cbs.contains d.name ||
        (env.entry d.name).isSome || d.computedOnce || d.flatOf?.isSome then continue
    let (w, u) := Gear.Fresh.take used (Made.hpl.name d.name)
    workers := workers.insert d.name w
    used := u
  if workers.isEmpty then return (ds, used)
  let flats := workers.filter fun f _ =>
    (env.decls[f]?).any fun d =>
      let fits (t : Place.TL) := t.lay != .obj || sameSlot steps t.key
      fits d.ret && d.params.all (fits ·.2)
  let rename (targets : Ren) (e : Expr) := match e with
    | .call f xs => Expr.call (targets.getD f f) xs
    | _ => catchall% e
  let decls := ds.flatMap fun d =>
    let targets := if d.flatOf?.isSome then flats else workers
    let body := d.body.map { bind := fun x t ct e k => .let x t ct (rename targets e) k }
    match workers[d.name]? with
    | none => [{ d with body }]
    | some w => forward d { d with body } w
  return (decls, used)

def constsWithoutKeys (env : Rep.Env) (sigs : Sigs) : HashSet Lean.Name :=
  env.exts.fold (init := ({} : HashSet Lean.Name)) fun s n e =>
    if Boundary.extResultSite e == some .constRead && (sigs.getD n {}).ret.isNone && !env.decls.contains n then s.insert n else s

def constKeys (unknown : HashSet Lean.Name) (ds : List Decl) : List Key :=
  if unknown.isEmpty then [] else
  ds.foldl (fun ks d => d.body.fold (fun ks node => match node with
    | .let _ t _ (.prim f []) _ =>
      if t.lay == .obj && t.key.explicit && unknown.contains f then (t.key, false) :: ks else ks
    | _ => catchall% ks) ks) []

private def residualResult (n : Nat) : Ty.Lean → Option Ty.Lean
  | .mdata _ k => residualResult n k
  | k => if n == 0 then some k else match k with
    | .arrow _ r => residualResult (n - 1) r
    | _ => none

private def closurePort (table : Lower.Table) (formal : Place.TL) (actual : Ty.Lean) : Place.TL := Id.run do
  let key := formal.key.eraseVars
  let base := (Place.TL.stated key formal.lay).annotate formal.annotation
  unless formal.lay == .obj && key.elem?.isSome && key.anyHead && !actual.anyHead && !actual.hasVar &&
      key.mergeEvidence? actual == some actual do return base
  let some t@(.arr _) := table.canon actual | return base
  if Ty.leg {} false t == .keep then return base
  return (Place.TL.stated actual .obj).setHint (some t)

private def closureAdapter (table : Lower.Table) (env : Rep.Env) (f : Lean.Name) (arity : Nat)
    (captured : List Ty.Lean) (residual : Ty.Lean) : Option Decl := do
  let (ps, ret, voids, mk) ← match env.decls[f]? with
    | some d => some (d.formals.map (·.tl), d.ret, d.voids, Expr.call f)
    | none => do
      let e ← env.exts[f]?
      guard (e.kind matches .standard _ | .inline _ | .lean _ | .hpl ..)
      let (ps, ret) ← (extClosureSignature e).toOption
      pure (ps, ret, e.voids, Expr.prim f)
  guard (arity == ps.length + voids.length && captured.length < arity)
  let n := arity - captured.length
  let actual := captured ++ residual.arguments.take n
  let result := closurePort table ret ((residualResult n residual).getD .anyTy)
  let params := (voidSlots voids arity ps).zipIdx.filterMap fun (p, i) =>
    p.map fun t => (i, closurePort table t (actual[i]?.getD .anyTy))
  guard (result.key != ret.key.eraseVars || (params.zip ps).any fun ((_, t), p) => t.key != p.key.eraseVars)
  let args := params.map fun (x, _) => Operand.of x
  let tag := Made.pap
  return { name := tag.name f, internal := true, made := [(f, tag)], formals := params.map Decl.Param.plain, voids, ret := result,
           body := .let arity result false (mk args) (.ret (.of arity)) }

public def adaptClosures (table : Lower.Table) (p : Program) : Program := Id.run do
  let env := Rep.Env.of p
  let mut used := Fresh.used p
  let mut entries : HashMap (Lean.Name × List Ty.Lean × Ty.Lean) Lean.Name := {}
  let mut extra := #[]
  let mut decls := #[]
  for d in p.decls do
    let mut replacements : HashMap Var Lean.Name := {}
    let keys := Thunk.mk fun _ => d.keyMap
    for node in d.body.nodes do
      let .let x t _ (.pap f _ n ys) _ := node | continue
      let captured := ys.map fun y => keys.get.getD y.var .anyTy
      let some adapter := closureAdapter table env f n captured t.key | continue
      let key := (f, adapter.keySig)
      if let some name := entries[key]? then
        replacements := replacements.insert x name
      else
        let (name, taken) := Gear.Fresh.take used adapter.name
        used := taken
        entries := entries.insert key name
        extra := extra.push { adapter with name }
        replacements := replacements.insert x name
    if replacements.isEmpty then decls := decls.push d
    else
      let body := d.body.map { bind := fun x t ct e k => match e with
        | .pap f sym n ys => .let x t ct (.pap (replacements.getD x f) sym n ys) k
        | _ => catchall% .let x t ct e k }
      decls := decls.push { d with body }
  return p.withDecls (decls.toList ++ extra.toList)

private def closureSites (p : Program) := p.decls.flatMap fun d => papSites d.body ++ staticClos d.body ++ d.bakedClosures

private def primEntries (env : Rep.Env) (p : Program) (sites : List (Lean.Name × Nat × Nat)) : Except Error Program := do
  if sites.isEmpty then return p
  return p.withDecls (← adapt env {} {} {} (Fresh.used p) {} sites p.decls)

public def primitiveClosures (p : Program) : Except Error Program :=
  primEntries (Rep.Env.of p) p (closureSites p)

public def lower (table : Lower.Table) (leanVisible : Lean.Name → Bool) (p : Program) : Except Error Program := do
  let env := Rep.Env.of p
  let sigs := p.exts.foldl (fun m e => m.insert e.name (extSig e)) ({} : Sigs)
  let visible := p.decls.foldl (init := env.visible) fun vis d =>
    if d.baked.isSome || d.global.isSome || (leanVisible d.name && !d.once) || Lower.abiFixed d then vis.insert d.name else vis
  let sigs := p.decls.foldl (fun m d => m.insert d.name (declSig { env with visible } d)) sigs
  let consts := constsWithoutKeys env sigs
  let sites := closureSites p
  let roots := sigs.fold (fun ks _ s => s.keys.map (·, false) ++ ks) []
  let roots := sites.foldl (fun ks (f, _, _) => (sigs.getD f {}).keys.map (·, true) ++ ks) roots
  let roots := constKeys consts p.decls ++ roots
  let data := p.datas
  let srcs ← sources data roots
  let table := table.extend srcs.keys
  let p := p.withAdts (table.adts p)
  let adts := p.adtMap
  let steps ← visit { table, data, adts, shaped := Ty.leanShaped adts } srcs roots
  let needed := changed steps
  if needed.isEmpty then return ← primEntries env p sites
  let keys := needed.toList.mergeSort fun a b => if a.1 == b.1 then !a.2 || b.2 else a.1.text true ≤ b.1.text true
  let (enter, used) := nameMap keys true (Fresh.used p)
  let (leave, used) := nameMap keys false used
  let (entries, incoming, used) ← callbacks keys enter leave used
  let (inverse, outgoing, used) ← callbacks keys leave enter used
  let (baked, used) := bakedImages p.decls steps keys enter leave used
  let active := sigs.fold (init := ({} : Sigs)) fun m n s =>
    let s := s.active enter
    if s.keys.isEmpty then m else m.insert n s
  let (decls, used) := split env active steps p.decls used
  let mut workers : HashMap Lean.Name Decl := {}
  for d in decls do
    let some f := d.madeAs .hpl | continue
    let some base := env.decls[f]? | continue
    if env.cbs.contains f || !slotWorker table steps base d then continue
    if workers.contains f then throw (.other s!"unbox: ambiguous closure worker for {f}")
    workers := workers.insert f d
  let decls := decls.map fun d =>
    if d.flatOf?.isSome then ((rewrite sigs consts enter leave baked d).run d.firstVar).1
    else if active.contains d.name || d.body.any (fun
      | .let _ _ _ (.call f _) _ | .let _ _ _ (.prim f _) _ => active.contains f || consts.contains f
      | _ => catchall% false) then ((rewrite active consts enter leave baked d).run d.firstVar).1 else d
  let decls ← adapt env sigs enter leave used workers sites decls
  let fields := fun k => match steps[k]? with
    | some (.cells cs) => some cs
    | _ => none
  let decls := (loopApply entries fields enter leave (p.withDecls decls)).decls
  let helpers ← keys.flatMapM fun k => do
    let some step := steps[k]? | throw (.other s!"unbox: no boundary plan for {k.1}")
    let some a := enter[k]? | throw (.other s!"unbox: no entry for {k.1}")
    let some b := leave[k]? | throw (.other s!"unbox: no exit for {k.1}")
    let pair := [← helper enter entries inverse true k a step, ← helper leave inverse entries false k b step]
    let some c := baked.enter[k]? | return pair
    if c == a then return pair
    let some d := baked.leave[k]? | throw (.other s!"unbox: no baked exit for {k.1}")
    return pair ++ [← helper baked.enter entries inverse true k c step, ← helper baked.leave inverse entries false k d step]
  let helpers := helpers ++ incoming ++ outgoing
  let graph := helpers.foldl (fun g d => g.insert d.name (d.body.collect fun
    | .let _ _ _ e _ => e.refs.map Prod.snd
    | _ => catchall% [])) ({} : Gear.Graph Lean.Name)
  let used := decls.foldl (fun ns d => d.body.fold (fun s node => match node with
    | .let _ _ _ (.call f _) _ | .let _ _ _ (.op (.clo (.test (.decl f ..) _)) _) _ =>
      if graph.contains f then s.insert f else s
    | _ => catchall% s) ns) ({} : HashSet Lean.Name)
  let live := graph.reach used.toList
  return constConversions (p.withDecls (decls ++ helpers.filter (live.contains ·.name))) (some (HashSet.ofList (enter.values ++ baked.enter.values)))

end Hpl.Unbox.Images
