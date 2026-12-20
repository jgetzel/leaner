module

public import Hpl.Spec.PassCache
public import Hpl.Pass.ConstEval.Event
public import Hpl.Sem.Lib
import Hpl.Back.EmitC.Names
import HplRt.Layout
import Hpl.Pass.RC
import Hpl.Front.WalkP
import Hpl.Pass.RCTab
import Hpl.Spec.Lib
import Hpl.Front.IRUtil
import Hpl.Front.Fresh
import Std.Data.TreeMap.Basic
import Gear.Graph

public section

open Lean

namespace Hpl.ConstEval
open Interp Goals

def limSteps : Nat := 100000
def limCountedSteps : Nat := 1000000
def limModuleSteps : Nat := 4000000
def limBytes : Nat := 1048576
def limModuleBytes : Nat := 67108864
def limDepth : Nat := 1000000

private inductive Outcome where
  | fuel
  | kept (why : Reason)
  | baked (value : Baked ⊕ Lit) (bytes : Nat)

private structure CRec where
  name : Name
  steps : Nat
  counted : Bool
  outcome : Outcome

private def CRec.value? (r : CRec) : Option (Baked ⊕ Lit) :=
  match r.outcome with
  | .baked v _ => some v
  | .fuel | .kept _ => none

private def thunkTag : Nat := HplRt.Layout.Tag.thunk.toNat

private def thunkPrims : List (Lean.Name × Prim) :=
  [(`Thunk.mk, fun apply args => do
      let some f := args.getLast? | bug "Thunk.mk: arity"
      alloc (.ctor thunkTag #[← apply f [.box 0]] .empty)),
   (`Thunk.pure, fun _ args => do
      let some v := args.getLast? | bug "Thunk.pure: arity"
      alloc (.ctor thunkTag #[v] .empty)),
   (`Thunk.get, fun _ args => do
      let some t := args.getLast? | bug "Thunk.get: arity"
      let .ctor tag #[v] _ ← getObj t | bug "Thunk.get: a thunk expected"
      unless tag == thunkTag do bug "Thunk.get: a thunk expected"
      return v)]

private def thunked (m : Std.HashMap Name Prim) : Std.HashMap Name Prim := thunkPrims.foldl (fun m (n, p) => m.insert n p) m

private structure Out where
  clo : Name → Except String (String × Nat) := fun f => throw s!"a closure of `{f}`"
  objs : Array Baked.Obj := #[]
  names : Std.HashMap Nat Nat := {}
  bytes : Nat := 0

private abbrev EM := StateT Out (Except String)

private def addObj (o : Baked.Obj) (a : Nat) : EM Baked.Ref := do
  let bytes := (← get).bytes + o.bytes
  if bytes > limBytes then throw s!"more than {limBytes} bytes"
  modifyGet fun s =>
    (.obj s.objs.size, { s with objs := s.objs.push o, bytes, names := s.names.insert a s.objs.size })

private def elemBytes (el : Ty) (xs : Array Val) : Except String (Nat × List UInt8) := do
  let le (k : Nat) (v : UInt64) : List UInt8 := (List.range k).map fun i => (v >>> (8 * i).toUInt64).toUInt8
  match el with
  | .u8 => return (1, ← xs.toList.mapM fun | .int n => pure (n.toUInt8) | _ => throw "a ByteArray element is not a byte")
  | .f64 => return (8, (← xs.toList.mapM fun | .f64 x => pure (le 8 x.toBits) | _ => throw "a FloatArray element is not a Float").flatten)
  | t@(.bool) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f32) | t@(.obj) | t@(.int) | t@(.struct ..) | t@(.arr _) | t@(.adt _) | t@(.sum _) | t@(.u128) => throw s!"a scalar array of {t.show} (not Lean's layout)"

private def objRef (heap : Array Cell) (depth : Nat) (v : Val) : EM Baked.Ref := do
  match v with
  | .box n => if n < 2 ^ 63 then return .box n else throw "a tagged scalar above 2^63"
  | .ref a =>
    if let some i := (← get).names[a]? then return .obj i
    let depth + 1 := depth | throw "a cyclic constant"
    let some c := heap[a]? | throw s!"dangling reference #{a}"
    if c.freed then throw s!"bug: the value holds a released object #{a}"
    match c.obj with
    | .ctor tag os data =>
      if tag == thunkTag && os.size == 1 && data.isEmpty then
        let v ← objRef heap depth os[0]!
        return ← addObj (.thunk v) a
      if tag > HplRt.Layout.Tag.maxCtor.toNat then throw s!"constructor tag {tag}"
      let fs ← os.mapM (objRef heap depth)
      addObj (.ctor tag fs data) a
    | .str s => addObj (.str s) a
    | .arr xs =>
      let es ← xs.mapM (objRef heap depth)
      addObj (.arr es) a
    | .sarr el xs =>
      let (es, bs) ← (elemBytes el xs : Except String _)
      addObj (.sarr es xs.size (ByteArray.mk bs.toArray)) a
    | .nat k =>
      if k < 2 ^ 63 then throw s!"bug: a big Nat below 2^63"
      addObj (.big k) a
    | .bigint k =>
      if -2 ^ 31 ≤ k && k < 2 ^ 31 then throw s!"bug: a big Int in [-2^31, 2^31)"
      addObj (.big k) a
    | .clo f arity os =>
      let (sym, k) ← ((← get).clo f : Except String _)
      if k != arity then throw s!"a closure of `{f}` of arity {arity}, its entry takes {k}"
      let fs ← os.mapM (objRef heap depth)
      addObj (.clo f (some sym) arity fs) a
    | .mref _ => throw "an IO.Ref"
  | _ => throw "a scalar where an object is expected"

private def CRec.attempt (r : CRec) : Attempt :=
  { steps := r.steps, counted := r.counted, status := match r.outcome with
    | .baked (.inl b) bytes => .baked bytes b.objs.size
    | .baked (.inr _) bytes => .baked bytes 0
    | .fuel => .fuel
    | .kept why => .kept why }

def bakeRoots (lib : LibTable) (localExtern : Name → Bool) (p : Program) (extra : List ExtFn) :
    Std.HashMap Name ExtFn × Std.HashMap Name Prim × List Name :=
  let exts : Std.HashMap Name ExtFn := (p.addExtDefaults extra).extMap
  let local_ : NameSet := p.decls.foldl (·.insert ·.name) {}
  let prims := thunked (primsOf {})
  let roots := (exts.toArray.map (·.1)).qsort Name.quickLt |>.toList.filter fun n =>
    !local_.contains n && !rawTab.contains n && !prims.contains n && !localExtern n &&
      !(exts[n]?.any fun e => (lib.prim n e.params.length).any (!·.2))
  (exts, prims, roots)

private def writable (counted : Bool) (a : Val) : M (Nat × Array Val) := do
  let .ref r := a | bug "array expected"
  let o ← getObj a
  let r ← if counted then do
      if ← exclusive r then pure r else
        for ch in o.children do incVal ch
        let .ref r' ← alloc o | bug "alloc"
        decVal a
        pure r'
    else do
      let .ref r' ← alloc o | bug "alloc"
      pure r'
  let xs ← elems (.ref r)
  setElems r #[]
  return (r, xs)

private def setSpecs : List (Lean.Name × Nat × Nat × Nat × Bool × Bool) :=
  Prim.table (· matches .arr _ .uset | .arr _ .set | .arr _ .set!) fun r => do
    pure (r.name, ← r.arg? .arr, ← r.arg? .idx, ← r.arg? .val, r.op matches .arr _ .uset, !(r.op matches .arr _ .set!))

private def arrayPrims : List (Lean.Name × RawPrim) :=
  let push (n : Lean.Name) (ai : Nat) : Lean.Name × RawPrim := (n, fun counted _ args => do
    let (some a, some x) := (args[ai]?, args[ai + 1]?) | bug s!"{n}: arity"
    let (r, xs) ← writable counted a
    setElems r (xs.push x)
    return .ref r)
  let size (n : Lean.Name) (ai : Nat) (usize : Bool) : Lean.Name × RawPrim := (n, fun _ _ args => do
    let some a := args[ai]? | bug s!"{n}: arity"
    let k := (← elems a).size
    return if usize then .int k.toUInt64 else .box k)
  Prim.table (· matches .arr _ .push | .arr _ .size | .arr _ .usize) (fun r => do
    let ai ← r.arg? .arr
    pure (if r.op matches .arr _ .push then push r.name ai else size r.name ai (r.op matches .arr _ .usize))) ++
  [(`Array.emptyWithCapacity, fun _ _ _ => alloc (.arr #[]))] ++
  setSpecs.map fun (n, ai, ii, vi, usize, proof) => (n, fun counted _ args => do
    let (some a, some i, some v) := (args[ai]?, args[ii]?, args[vi]?) | bug s!"{n}: arity"
    let k := (← elems a).size
    let i? : Option Nat := if usize then (match i with | .int j => if j.toNat < k then some j.toNat else none | _ => none) else smallIdx i k
    let some j := i?
      | if proof then bug s!"{n}: index out of bounds despite its proof"
        panicEv "index out of bounds"
        if counted then decVal v
        return a
    let (r, xs) ← writable counted a
    if counted && (← getObj (.ref r)) matches .arr _ then decVal xs[j]!
    setElems r (xs.set! j v)
    return .ref r)

private def constGaps (cx : Ctx) (ix : PassCache.Facts.Index) : List (Name × String) :=
  (constNames cx).filterMap fun n => if cx.consts0.contains n then none else
    some (n, if ix.init n then "filled by an [init] declaration" else
      match (constVal 100000000 (initCx cx) n).run { heap := cx.heap0, consts := cx.consts0 } with
      | .error e => s!"its initialiser stops: {e.str}"
      | .ok (_, st) =>
        if st.panics.size > 0 then "its initialiser panics" else if !st.out.isEmpty then "its initialiser prints" else "its initialiser leaves a hole")

def bakeCtx (lib : LibTable) (p0 : List Decl) (pre : Driver.Pre) (facts : PassCache.Facts) (p : Program) (full : Bool := false) : Ctx :=
  let cx := if full then
      let cx0 := judgeCx0 lib pre facts p0 p (fun n e => denied n.toString e) (arrayPrims.foldl (fun m (n, q) => m.insert n q) rawTab)
      withInit { cx0 with prims := thunked cx0.prims, lazyConsts := true }
    else judgeCx lib pre facts p0 p
  { cx with whyNot := Std.HashMap.ofList (pre.bakeWhy ++ constGaps cx facts.index) }

private def collides (base : Ctx) (p0 : List Decl) (pre : Driver.Pre) (os : Array Decl) : Option Name :=
  let taken : NameSet := (pre.bakeAux ++ p0).foldl (·.insert ·.name) {}
  os.foldl (fun first o =>
    if (base.exts.contains o.name || taken.contains o.name) && first.all (Name.quickLt o.name) then some o.name
    else first) none

private def rootExpr (c : Code) : Option Expr := Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ e (.ret _, _) => some e
  | .let _ _ _ _ (_, k) => k ()
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => none) () c

private def immediate (word : Nat) (t : Ty) (v : Val) : Option Lit :=
  if word != 64 then none else
  match t, v with
  | .f64, .f64 x => if x.isNaN then none else some (.f64 x.toBits)
  | .f32, .f32 x => if x.isNaN then none else some (.f32 x.toBits)
  | .bool, .int n => if n ≤ 1 then some (.bool (n == 1)) else none
  | _, .int n => catchall% if t.isWord && mask t n == n then some (.int t n.toNat) else none
  | _, _ => catchall% none

private def countedCx (cx : Ctx) : Ctx :=
  let all := cx.decls.fold (fun m k v => if m.contains k then m else m.insert k v) cx.aux
  let ds := (all.toList.map (·.2)).mergeSort fun a b => Name.quickLt a.name b.name || a.name == b.name
  let exts := (cx.exts.toList.map (·.2)).mergeSort fun a b => Name.quickLt a.name b.name || a.name == b.name
  { cx.withDecls ((RC.counts (modes := true) { decls := ds, exts }).declMap) with counted := true }

private abbrev Closures := Std.HashMap Name (String × Nat)

private def encode (clos : Closures) (word : Nat) (heap : Array Cell) (t : Ty) (v : Val) : Outcome := Id.run do
  if t.isScalar then
    let some l := immediate word t v | return .kept (.noLiteral t)
    return .baked (.inr l) 0
  let clo (f : Name) : Except String (String × Nat) := match clos[f]? with
    | some e => .ok e
    | none => .error s!"a closure of `{f}`, a function of another module or of hpl's making"
  match (objRef heap heap.size v).run { clo } with
  | .error e => return .kept (.text e)
  | .ok (root, out) => return .baked (.inl { root, objs := out.objs }) out.bytes

private def evalCand (cx : Ctx) (clos : Closures) (word budget : Nat) (d : Decl) : CRec × Option (Array Cell × Val) :=
  let run : M Val := do
    let v ← callFn limDepth cx d.name []
    persist limDepth v
    return v
  let record (steps : Nat) (outcome : Outcome) : CRec := { name := d.name, steps, counted := cx.counted, outcome }
  match run.run (cx.start budget) with
  | .error .fuel => (record budget .fuel, none)
  | .error e => (record budget (.kept (.text e.str)), none)
  | .ok (v, st) =>
    let done := record (budget - st.steps)
    if !st.panics.isEmpty then (done (.kept .panics), none)
    else if !st.out.isEmpty then (done (.kept .prints), none)
    else
      let heap := freeFrom cx.heap0.size st.heap
      let result := encode clos word heap d.ret.lay v
      (done result, if result matches .baked .. then some (heap, v) else none)

private def sizeOrder (a b : Nat × Name) : Ordering :=
  if a.1 == b.1 then a.2.quickCmp b.2 else compare a.1 b.1

private structure Admission where
  accepted : Std.TreeMap (Nat × Name) CRec sizeOrder := {}
  bytes : Nat := 0
  kept : Array CRec := #[]

private def Admission.add (s : Admission) (r : CRec) : Admission := Id.run do
  let .baked _ size := r.outcome | return { s with kept := s.kept.push r }
  let accepted := s.accepted.insert (size, r.name) r
  let bytes := s.bytes + size
  if bytes ≤ limModuleBytes then return { s with accepted, bytes }
  let (k, lost) := accepted.maxEntryD ((size, r.name), r)
  let lost := { lost with outcome := .kept (.moduleBytes limModuleBytes) }
  return { accepted := accepted.erase k, bytes := bytes - k.1, kept := s.kept.push lost }

private def Admission.records (s : Admission) : Array CRec :=
  (s.accepted.foldl (fun a _ r => a.push r) s.kept).qsort fun a b => Name.quickLt a.name b.name

private def stepShare (available count limit : Nat) : Nat :=
  min limit (available / count)

private def dependencyGroups (ds : Array Decl) : Array (Array Decl) × NameSet :=
  let byName : Std.HashMap Name Decl := ds.foldl (fun m d => m.insert d.name d) {}
  let calls := ds.foldl (init := ({} : Gear.Graph Name)) fun g d =>
    g.insert d.name (d.body.callees.filter byName.contains)
  let used : NameSet := calls.fold (fun s _ ns => ns.foldl (·.insert ·) s) {}
  if used.isEmpty then (#[ds], {}) else
  let names := ((ds.map (·.name)).qsort Name.quickLt).toList
  let neighbors := calls.fold (fun g n ns => g.insert n (ns ++ g.getD n [])) (Gear.Graph.transposeOn calls names)
  let groups := Gear.Graph.assign neighbors names #[]
  let order (group : List Name) := Gear.Graph.topo? (Gear.Graph.ofNodes (calls.getD · []) group) group
  match groups.mapM order with
  | none => (#[ds], {})
  | some batches => (batches.map fun ns => ns.filterMap (byName[·]?), used)

private def bindConstant (cx : Ctx) (d : Decl) (heap : Array Cell) (value : Val) : Ctx :=
  let ext : ExtFn := { name := d.name, kind := .const d.name.toString true, params := [], ret := d.ret.lay }
  { cx with heap0 := heap, consts0 := cx.consts0.insert d.name value,
            decls := cx.decls.erase d.name, keys := cx.keys.erase d.name, exts := cx.exts.insert d.name ext }

private def onceBaked (cx : Ctx) (clos : List (Name × String × Nat)) (ds : Array Decl) (word : Nat := 64) (counted : Bool := false) :
    Array CRec := Id.run do
  let clos : Closures := Std.HashMap.ofList clos
  let budget := stepShare limModuleSteps ds.size limSteps
  let mut spent := 0
  let mut pending := #[]
  let mut admission : Admission := {}
  let (groups, used) := if counted then (#[ds], {}) else dependencyGroups ds
  for group in groups do
    let mut inputs := cx
    for d in group do
      let (r, saved) := evalCand inputs clos word budget d
      if used.contains d.name then
        if let some (heap, v) := saved then inputs := bindConstant inputs d heap v
      spent := spent + r.steps
      if counted && r.outcome matches .fuel then
        pending := pending.push d
      else
        admission := admission.add r
  if pending.isEmpty then return admission.records
  let share := stepShare (limModuleSteps - spent) pending.size limCountedSteps
  if share ≤ budget then
    for d in pending do
      admission := admission.add { name := d.name, steps := budget, counted := false, outcome := .kept (.moduleSteps share) }
  else
    let ctx := countedCx cx
    for d in pending do
      let (r, _) := evalCand ctx clos word share d
      admission := admission.add { r with steps := budget + r.steps }
  return admission.records

def judge (lib : LibTable) (base : Ctx) (p0 : List Decl) (pre : Driver.Pre) (p : Program) (word : Nat) (all fresh : Array Decl) :
    Std.HashMap Name Verdict :=
  if fresh.isEmpty then {} else
  if let some n := collides base p0 pre all then
    fresh.foldl (fun m o => m.insert o.name { attempt := some { status := .kept (.collision n) } }) {}
  else
  let ds := p.decls ++ all.toList
  let cx := base.withDecls (declMap ds)
  let natRet : Std.HashSet Name := ds.foldl (fun s d => if d.natRet then s.insert d.name else s) {}
  let isNat (o : Decl) : Bool := match rootExpr o.body with
    | some (.prim f _) => lib.natRet f
    | some (.call g _) => natRet.contains g
    | _ => catchall% false
  let byName : Std.HashMap Name Decl := fresh.foldl (fun m d => m.insert d.name d) {}
  (onceBaked cx pre.clos fresh word).foldl (fun acc r =>
    let (b, imm) := match r.value? with
      | some (.inr l) => (none, some l)
      | some (.inl b) => (some b, if b.objs.isEmpty && (byName[r.name]?.any isNat) then match b.root with
          | .box n => some (Lit.nat n)
          | .obj _ => none else none)
      | none => (none, none)
    let drop := imm.isSome || b.any (·.objs.isEmpty)
    acc.insert r.name { drop, baked := if drop then none else b, attempt := some r.attempt, literal := imm }) {}

private def libReads (p : Program) (tc : NameSet) : Std.HashMap Name (Option Place.TL) :=
  if tc.isEmpty then {} else
  let defined : NameSet := p.decls.foldl (·.insert ·.name) {}
  let read (m : Std.HashMap Name (Option Place.TL)) : Code → Std.HashMap Name (Option Place.TL)
    | .let _ t _ (.prim g []) _ =>
      if defined.contains g || !tc.contains g then m else
      let t := t.semantic
      m.alter g fun
        | none => some (some t)
        | some prior => some (prior.filter (·.beq t))
    | _ => catchall% m
  p.decls.foldl (fun m d => d.body.fold read m) {}

private def libCandidates (reads : Std.HashMap Name (Option Place.TL)) : Array Decl :=
  let ds := reads.toArray.filterMap fun (g, t) => do
    let t ← t
    guard (t.lay == .obj || t.lay.isScalar)
    return ({ name := g, formals := [], ret := t, body := .let 0 t false (.prim g []) (.ret (.of 0)), once := true, internal := true } : Decl)
  ds.qsort fun a b => Name.quickLt a.name b.name

private def readLiteral (d : Decl) : Baked ⊕ Lit → Option Lit
  | .inr l => some l
  | .inl b => do
    let .box n := b.root | none
    return if d.ret.key.isNat || d.natRet then .nat n else .static (.scalar n)

def bakeProgram (lib : LibTable) (p0 : List Decl) (facts : PassCache.Facts) (p : Program) (pre : Driver.Pre) (skip : Name → Bool := fun _ => false) : Program × Array Event :=
  let value (d : Decl) : Bool := d.global == some .value && (d.ret.lay == .obj || d.ret.lay.isScalar)
  let cand (d : Decl) : Bool := d.params.isEmpty && d.baked.isNone && !skip d.name && ((d.once && d.ret.lay == .obj) || value d)
  let cands := p.decls.filter cand
  let reads := libReads p (pre.tcConsts.foldl (·.insert ·) {})
  let libDecls := libCandidates reads
  if cands.isEmpty && libDecls.isEmpty then (p, #[]) else
  let cx := bakeCtx lib p0 pre facts p (full := true)
  let recs := onceBaked cx pre.clos (cands.toArray ++ libDecls) (counted := true)
  let m : Std.HashMap Name (Baked ⊕ Lit) := recs.foldl (fun m r => match r.value? with
    | some value => m.insert r.name value
    | none => m) {}
  let copies := if libDecls.isEmpty then [] else (Fresh.named (Fresh.used p) libDecls.toList (fun d => do
    let .inl b ← m[d.name]? | none
    guard (b.root matches .obj _)
    return ({ d with name := Made.data.name d.name, made := (d.name, .data) :: d.made, baked := some b }, ())) fun d copy _ => (d.name, copy)).1
  let redirects : Std.HashMap Name Expr := copies.foldl (fun rs (n, d) => rs.insert n (.call d.name [])) {}
  let record (rs : Std.HashMap Name Expr) (d : Decl) :=
    match m[d.name]?.bind (readLiteral d) with
    | some l => rs.insert d.name (.lit l)
    | none => rs
  let (globals, calls) := cands.foldl (fun (gs, cs) d =>
    if value d then (record gs d, cs) else (gs, record cs d)) (libDecls.foldl record redirects, {})
  let redirect (c : Code) : Code := if globals.isEmpty && calls.isEmpty then c else c.rewriteLets fun _ e => match e with
    | .prim g [] => globals[g]?
    | .call g [] => calls[g]?
    | _ => catchall% none
  let p := p.mapDecls fun d =>
    let d := { d with body := redirect d.body }
    if !cand d then d else match m.get? d.name with
      | some (.inl b) => if d.ret.lay == .obj then { d with baked := some b } else d
      | some (.inr l) => if value d && d.ret.lay.isScalar then { d with body := .let 0 d.ret false (.lit l) (.ret (.of 0)) } else d
      | none => d
  (p.withDecls (p.decls ++ copies.map (·.2)),
   (recs.filter (!reads.contains ·.name)).map fun r => { name := r.name, attempt := r.attempt })

end Hpl.ConstEval
