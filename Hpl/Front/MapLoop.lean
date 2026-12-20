module

public import Lean.Compiler.LCNF.Basic
import Hpl.Front.IR.Made
import Hpl.Front.LcnfWalk
import Hpl.Front.Prim
import Hpl.Front.Shape
public import Hpl.Front.Import.Ask
import Lean.Compiler.LCNF.AlphaEqv
import Gear.Fix
import Std.Data.HashMap.AdditionalOperations
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.MapLoop

open Hpl.Import (LeanM constOf? throwMsg)

private def mkArr (S : Expr) : Expr := mkApp (.const ``Array []) S
private def natArr : Expr := mkArr (.const ``Nat [])

private def pairOf? (arr : Expr) : Expr → Option Expr
  | .app (.app (.const ``Prod us) a) s => if a == natArr then some (mkApp2 (.const ``Prod us) arr s) else none
  | _ => none
private def resTy (arr t : Expr) : Expr := if t == natArr then arr else (pairOf? arr t).getD t

def foldFields {α : Type} (node : Code .pure) (owner : α → FVarId → Option Expr)
    (add : α → FVarId → Expr → α) (init : α) : LeanM α := do
  let refine (a : α) (x : FVarId) (mono field : Expr) :=
    if !field.isErased && Shape.instOf mono field then add a x field else a
  match node with
  | .let l _ =>
    let .proj n i x := l.value | return init
    let some t := owner init x | return init
    let some (.inductInfo { ctors := [c], .. }) ← constOf? n | return init
    let some fs ← Shape.fieldShapes t.consumeMData c | return init
    let some f := fs[i]? | return init
    return refine init l.fvarId l.type f
  | .cases cs =>
    let some t := owner init cs.discr | return init
    let mut out := init
    for a in cs.alts do
      let .alt c ps _ _ := a | continue
      if ps.isEmpty then continue
      let some fs ← Shape.fieldShapes t.consumeMData c | continue
      unless fs.size == ps.size do continue
      for p in ps, f in fs do out := refine out p.fvarId p.type f
    return out
  | _ => return init

private def types (d : Decl .pure) (c : Code .pure) : LeanM (Std.HashMap FVarId Expr) :=
  let bind (m : Std.HashMap FVarId Expr) (ps : Array (Param .pure)) := ps.foldl (fun m p => m.insert p.fvarId p.type) m
  Lcnf.foldM (fun m node => do
    let t := match node with
      | .let d _ => m.insert d.fvarId d.type
      | .fun d _ _ | .jp d _ => bind m d.params
      | .cases cs => cs.alts.foldl (fun m a => bind m a.getParams) m
      | _ => m
    foldFields node (fun m x => m[x]?) (fun m x f => m.insert x f) t) (bind {} d.params) c

private def calls (f : Name) (c : Code .pure) (acc : Array (Array (Arg .pure))) : Array (Array (Arg .pure)) :=
  Lcnf.fold (fun acc c => match c with
    | .let d _ => match d.value with | .const g _ as _ => if g == f then acc.push as else acc | _ => acc
    | _ => acc) acc c

private def callLets (f : Name) (c : Code .pure) (acc : Array (LetDecl .pure)) : Array (LetDecl .pure) :=
  Lcnf.fold (fun acc c => match c with
    | .let d _ => match d.value with | .const g _ _ => if g == f then acc.push d else acc | _ => acc
    | _ => acc) acc c

private def argFv? : Arg .pure → Option FVarId | .fvar v => some v | _ => none

private def resultOf : Expr → Expr
  | .forallE _ _ b _ => resultOf b
  | t => t

private def mapResult (t : Expr) (r : Expr → Expr) : Expr :=
  match t with
  | .forallE n d b bi => .forallE n d (mapResult b r) bi
  | t => r t

private def useTys (byName : Std.HashMap Name (Decl .pure)) (m : Decl .pure) (v : FVarId) (c : Code .pure) : Array Expr :=
  Lcnf.fold (fun acc c => match c with
    | .let d _ => match d.value with
      | .const g _ as => match byName[g]? with
        | some gd => as.zipIdx.foldl (fun acc (a, i) => if argFv? a == some v then (match gd.params[i]? with | some p => acc.push p.type | none => acc) else acc) acc
        | none => acc
      | _ => acc
    | .return w => if w == v then acc.push (resultOf m.type) else acc
    | _ => acc) #[] c

private def lets (c : Code .pure) (acc : Array (LetDecl .pure) := #[]) : Array (LetDecl .pure) :=
  Lcnf.fold (fun acc c => match c with
    | .let d _ => acc.push d
    | _ => acc) acc c

def outName (g : Name) : Name := Made.mapLoop.name g

def isOut (outs : Std.HashMap Name Name) (f : Name) : Bool := outs.contains f

private structure Out where
  src : FVarId
  out : FVarId
  idx : FVarId
  ip : Nat
  T : Expr
  next : Std.HashSet FVarId
  name : Name

private inductive Op where
  | uset (us : List Level) (a i x : FVarId)
  | uget (us : List Level) (a i : FVarId)
  | pair (us : List Level) (t1 t2 : Arg .pure) (a : FVarId) (s : Arg .pure)
  | call (g : Name) (us : List Level) (as : Array (Arg .pure))
  | other (v : LetValue .pure)

private def opOf : LetValue .pure → Op
  | .const ``Prod.mk us #[t1, t2, .fvar a, s] => .pair us t1 t2 a s
  | .const g us as => match Hpl.Prim.op? g, as with
    | some (.arr .arr .uset), #[_, .fvar a, .fvar i, .fvar x, _] => .uset us a i x
    | some (.arr .arr .uget), #[_, .fvar a, .fvar i, _] => .uget us a i
    | _, _ => .call g us as
  | v => .other v

private def outVar (bs : FVarId) : FVarId := ⟨.str bs.name "_hpl_out"⟩

structure KeyTypes where
  reads : Array FVarId := #[]
  separate : Std.HashMap FVarId Expr := {}
  vars : Std.HashMap FVarId Expr := {}
  ret : Option Expr := none

abbrev Keys := Std.HashMap Name KeyTypes

def withOutputKeys (outs : Std.HashMap Name Name) (keys : Keys) : Keys :=
  outs.fold (init := keys) fun m g base =>
    let k := keys.getD base {}
    m.insert g { k with vars := k.separate.fold (fun a x t => a.insert x t) k.vars }

private structure Updates where
  fills : Std.HashSet FVarId
  writes : Array (FVarId × FVarId)
  next : Name
  nextPos : Nat

private structure Continuation where
  name : Name
  closure : LetDecl .pure
  captured : FVarId
  results : Array FVarId

private structure Buffer extends Updates where
  pos : Nat
  var : FVarId
  reads : Array FVarId
  resume : Option Continuation := none

private def updates? (ls : Array (LetDecl .pure)) (fills : Std.HashMap FVarId FVarId) : Option Updates := do
  let mut writes := #[]
  let mut next : Option (Name × Nat) := none
  let mut live : Std.HashSet FVarId := {}
  for l in ls do
    match opOf l.value with
    | .uset _ a i x =>
      if fills[a]? == some i then writes := writes.push (l.fvarId, a, x)
    | .call g _ args =>
      if writes.isEmpty then continue
      for arg in args, i in [:args.size] do
        let some a := argFv? arg | continue
        if !writes.any (·.1 == a) then continue
        guard (next.all (· == (g, i)))
        next := some (g, i)
        live := live.insert a
    | .uget .. | .pair .. | .other _ => pure ()
  let some (target, nextPos) := next | none
  let stored := writes.filter (live.contains ·.1)
  return { fills := .ofArray (stored.map (·.2.1)), writes := stored.map fun (v, _, x) => (v, x), next := target, nextPos }

private def returns (c : Code .pure) : Array FVarId :=
  Lcnf.fold (fun vs node => match node with | .return v => vs.push v | _ => vs) #[] c

private def resumedBuffer? (d : Decl .pure) (pos : Nat) (bs : FVarId) (reads : Array FVarId)
    (fills : Std.HashMap FVarId FVarId) (find : Name → Option (Decl .pure)) (l : LetDecl .pure) : Option Buffer := do
  let .const g _ args := l.value | none
  let #[fill] := args.filterMap fun a => (argFv? a).filter fills.contains | none
  let index ← fills[fill]?
  let k ← find g
  guard (args.size < k.params.size && resultOf k.type == resultOf d.type)
  let .code c := k.value | none
  let captured (v : FVarId) := do
    let n ← args.findIdx? fun a => argFv? a == some v
    return (← k.params[n]?).fvarId
  let a ← captured fill
  let i ← captured index
  let body := lets c
  let u ← updates? body (.ofList [(a, i)])
  guard (u.next == d.name && u.nextPos == pos)
  let results := returns c
  guard (body.any fun bind => match bind.value with
    | .const f _ xs => f == d.name && results.contains bind.fvarId &&
        (xs[pos]? >>= argFv?).any fun x => u.writes.any (·.1 == x)
    | _ => false)
  let resume : Continuation := { name := g, closure := l, captured := a, results }
  return { u with pos, var := bs, reads, fills := {fill}, resume := some resume }

private def buffer? (d : Decl .pure) (ls : Array (LetDecl .pure)) (pos : Nat)
    (find : Name → Option (Decl .pure)) : Option Buffer := do
  let bs := (← d.params[pos]?).fvarId
  let zeros := ls.foldl (init := ({} : Std.HashSet FVarId)) fun m l => match l.value with
    | .lit (.nat 0) | .erased => m.insert l.fvarId
    | _ => m
  let mut reads := #[]
  let mut fills : Std.HashMap FVarId FVarId := {}
  for l in ls do
    match opOf l.value with
    | .uget _ a _ => if a == bs then reads := reads.push l.fvarId
    | .uset _ a i x => if a == bs && zeros.contains x then fills := fills.insert l.fvarId i
    | .call .. | .pair .. | .other _ => pure ()
  guard (!fills.isEmpty)
  if let some u := updates? ls fills then return { u with pos, var := bs, reads }
  let #[b] := ls.filterMap (resumedBuffer? d pos bs reads fills find) | none
  return b

private def bufferOf? (d : Decl .pure) (ls : Array (LetDecl .pure))
    (find : Name → Option (Decl .pure) := fun _ => none) : Option Buffer := do
  let [b] := (List.range d.params.size).filterMap fun i =>
    if d.params[i]!.type == natArr then buffer? d ls i find else none | none
  return b

private def Buffer.loops (d : Decl .pure) (b : Buffer) : Bool := b.next == d.name && b.nextPos == b.pos

private def bufferAt? (d : Decl .pure) : Option Buffer :=
  match d.value with
  | .code c => bufferOf? d (lets c)
  | _ => none

def isLoopWith (find : Name → Option (Decl .pure)) (d : Decl .pure) : Bool :=
  match bufferAt? d with
  | some b => b.loops d || (find b.next).any fun e => (bufferAt? e).any fun eb => eb.loops e && eb.pos == b.nextPos
  | none => false

def loopNames (monos : Array (Decl .pure)) : NameSet :=
  let byName : Std.HashMap Name (Decl .pure) := monos.foldl (fun m d => m.insert d.name d) {}
  monos.foldl (fun s d => if isLoopWith (byName[·]?) d then s.insert d.name else s) {}

def isLoop (d : Decl .pure) (lookup : Name → LeanM (Option (Decl .pure))) : LeanM Bool := do
  let some b := bufferAt? d | return false
  if b.loops d then return true
  let some e ← lookup b.next | return false
  return isLoopWith (fun n => if n == e.name then some e else none) d

private def declTypes (d : Decl .pure) (c : Code .pure) : LeanM (Std.HashMap FVarId Expr) := do
  let ts ← types d c
  return Lcnf.fold (fun m node => match node with
    | .let l _ => match l.value with
      | .const g .. => if Hpl.Prim.emptyOf? g == some .arr then m.insert l.fvarId (mkArr anyExpr) else m
      | _ => m
    | _ => m) ts c

private def outputType (c : Code .pure) (bs : FVarId) (arr : Expr) (declared : Expr)
    (hasProducer : FVarId → Bool) : LeanM (Expr × Std.HashMap FVarId Expr) := do
  let mut ts : Std.HashMap FVarId Expr := .ofList [(bs, arr)]
  for l in lets c do
    let .const g _ args := l.value | continue
    unless args.any fun a => (argFv? a).any ts.contains do continue
    let some (.ctorInfo cv) ← constOf? g | continue
    let template := mkAppN (mkConst cv.induct) (Array.ofFn fun i : Fin cv.numParams => Shape.placeholder i)
    let some fields ← Shape.fieldShapes template g | continue
    let mut params := l.type.getAppArgs
    for (a, field) in (args.extract cv.numParams).zip fields do
      let some x := argFv? a | continue
      let some t := ts[x]? | continue
      let .fvar ⟨.num `_hpl_ph i⟩ := field | continue
      if h : i < params.size then params := params.set i t
    ts := ts.insert l.fvarId (mkAppN l.type.getAppFn params)
  let returns := returns c
  let results := returns.filterMap fun x => ts[x]?
  let ret := results[0]?.getD declared
  unless results.all (· == ret) do throwMsg m!"leaner: incompatible map result types {results}"
  return (ret, returns.foldl (fun m x => if hasProducer x then m else m.insert x ret) ts)

private def commonType (ts : Array Expr) : Expr := Id.run do
  let mut t := anyExpr
  for e in ts do
    if Shape.instOf t e then t := e
    else if !Shape.instOf e t then return anyExpr
  return t

private abbrev Node := Name × Option FVarId
private abbrev Transfers := Std.HashMap Node (List Node)

private def edge (m : Transfers) (src dst : Node) : Transfers :=
  m.insert src (dst :: m.getD src [])

private def arrayTransfer? (p : Param .pure) (a : Arg .pure) : Option FVarId :=
  if p.type.consumeMData == natArr then argFv? a else none

private def transfers (monos : Array (Decl .pure)) : Transfers :=
  let ps := monos.foldl (init := ({} : Std.HashMap Name (Array (Param .pure)))) fun m d => m.insert d.name d.params
  monos.foldl (init := {}) fun edges d => Id.run do
    let .code c := d.value | return edges
    let add (edges : Transfers) (g : Name) (params : Array (Param .pure)) (args : Array (Arg .pure)) :=
      (params.zip args).foldl (fun m (p, a) => Id.run do
        let some x := arrayTransfer? p a | return m
        return edge m (d.name, some x) (g, some p.fvarId)) edges
    let init : Std.HashMap FVarId (Array (Param .pure)) := {}
    return (Lcnf.fold (fun (js, m) node => match node with
      | .jp j _ => (js.insert j.fvarId j.params, m)
      | .jmp j args => (js, add m d.name (js.getD j #[]) args)
      | .let l _ => match l.value with
        | .const g _ args =>
          let m := add m g (ps.getD g #[]) args
          (js, if l.type == natArr then edge m (g, none) (d.name, some l.fvarId) else m)
        | _ => (js, m)
      | .return x => (js, if resultOf d.type == natArr then edge m (d.name, some x) (d.name, none) else m)
      | _ => (js, m)) (init, edges) c).2

private def keyAt (k : KeyTypes) : Option FVarId → Option Expr
  | none => k.ret
  | some x => k.vars[x]?

private def propagate (edges : Transfers) (keys : Keys) : LeanM Keys := do
  let mut todo := keys.fold (init := []) fun acc n k => k.vars.fold (fun acc x t =>
    if t.isAppOfArity ``Array 1 && t != natArr && !t.appArg!.isConstOf ``lcAny then (n, some x, t) :: acc else acc) acc
  if todo.isEmpty then return keys
  let mut out := keys
  for _ in [0:edges.size + 1] do
    if todo.isEmpty then break
    let frontier := todo
    todo := []
    for (n, x, t) in frontier do
      for (g, y) in edges.getD (n, x) [] do
        if (keyAt (keys.getD g {}) y).isSome then continue
        let k := out.getD g {}
        if let some other := keyAt k y then
          if t != other then throwMsg m!"leaner: inconsistent array types `{t}` and `{other}` at {g} {y.map (·.name)}"
          continue
        out := out.insert g (match y with
          | some v => { k with vars := k.vars.insert v t }
          | none => { k with ret := some t })
        todo := (g, y, t) :: todo
  return out

private def entries (monos : Array (Decl .pure)) (loops : Std.HashMap Name Buffer) :
    Std.HashMap Name (Nat × Name) := Id.run do
  let redirects := monos.filterMap fun d => do
    let .code (.let l (.return v)) := d.value | none
    guard (l.fvarId == v && !loops.contains d.name)
    let .const g _ args := l.value | none
    guard (d.params.any (·.type == natArr))
    return (d, g, args)
  let round (out : Std.HashMap Name (Nat × Name)) : Std.HashMap Name (Nat × Name) := Id.run do
    let mut out := out
    for (d, g, args) in redirects do
      if out.contains d.name then continue
      let some (pos, target) := out[g]? | continue
      let some x := args[pos]? >>= argFv? | continue
      let some i := d.params.findIdx? fun p => p.fvarId == x && p.type == natArr | continue
      out := out.insert d.name (i, target)
    return out
  return Fix.shrink (fun out => (redirects.filter fun (d, _, _) => !out.contains d.name).size) round (loops.map fun _ b => (b.pos, b.next))

abbrev ReadTypes := Code .pure → KeyTypes → LeanM (Std.HashMap FVarId Expr)

def keyTypesWith (readTypes : ReadTypes) (monos : Array (Decl .pure)) : LeanM Keys := do
  let byName : Std.HashMap Name (Decl .pure) := monos.foldl (fun m d => m.insert d.name d) {}
  let mut loops : Std.HashMap Name Buffer := {}
  for d in monos do
    if !d.params.any (·.type == natArr) then continue
    let .code c := d.value | continue
    let some b := bufferOf? d (lets c) (byName[·]?) | continue
    loops := loops.insert d.name b
  loops := loops.filter fun _ b =>
    b.resume.all (fun k => !loops.contains k.name) &&
      loops[b.next]?.any fun e => e.pos == b.nextPos && e.next == b.next && e.nextPos == e.pos
  if loops.isEmpty then return {}
  let writers := loops.fold (init := ({} : Std.HashMap Name Buffer)) fun m g b =>
    m.insert ((b.resume.map (·.name)).getD g) b
  let inputs := entries monos loops
  let mut sites : Std.HashMap Name (Array (Name × LetDecl .pure × FVarId)) := {}
  let mut producers : Std.HashSet (Name × FVarId) := {}
  let mut tys : Std.HashMap Name (Std.HashMap FVarId Expr) := {}
  for d in monos do
    if d.params.isEmpty then continue
    let .code c := d.value | continue
    let mut used := loops.contains d.name || writers.contains d.name
    for l in lets c do
      let .const g _ args := l.value | continue
      let some (pos, target) := inputs[g]? | continue
      let some a := args[pos]? >>= argFv? | continue
      if writers[d.name]?.any fun caller => caller.next == g && caller.writes.any (·.1 == a) then continue
      sites := sites.insert target ((sites.getD target #[]).push (d.name, l, a))
      producers := producers.insert (d.name, l.fvarId)
      used := true
    if used then tys := tys.insert d.name (← declTypes d c)
  let group := monos.filter fun d => loops.contains d.name
  let edges := transfers monos
  let mut known : Std.HashMap Name (Expr × Expr × Std.HashMap FVarId Expr) := {}
  let mut keys : Keys := {}
  for _ in [0:2 * group.size + 1] do
    let resolved ← propagate edges keys
    let operand (g : Name) (x : FVarId) : LeanM Expr := do
      if let some t := (resolved.getD g {}).vars[x]? then return t
      if producers.contains (g, x) || loops[g]?.any (·.reads.contains x) then return anyExpr
      let some t := (tys.getD g {})[x]? | throwMsg m!"leaner: unknown map operand {x.name} in `{g}`"
      return t.consumeMData
    let mut changed := false
    for d in group do
      let some b := loops[d.name]? | continue
      let .code c := d.value | continue
      let calls := sites.getD b.next #[]
      let src := commonType (← calls.mapM fun (g, _, a) => do
        if inputs.contains g && !loops.contains g then return anyExpr
        let t ← operand g a
        return if t.isAppOfArity ``Array 1 then t.appArg! else anyExpr)
      let prior := known[d.name]?
      let reads ← match prior with
        | some (s, _, reads) => if s == src then pure reads else inferReads readTypes c b src
        | none => inferReads readTypes c b src
      let dst := commonType (← b.writes.mapM fun (_, x) =>
        if let some k := b.resume then operand k.name x
        else match reads[x]? with | some t => pure t | none => operand d.name x)
      if prior.any (fun (s, t, _) => s == src && t == dst) then continue
      known := known.insert d.name (src, dst, reads)
      changed := true
      let arr := mkArr dst
      let storage := if src == dst then arr else mkArr anyExpr
      let (ret, outputs) ← outputType c b.var arr (resultOf d.type) fun x => producers.contains (d.name, x)
      let mut vars := (keys.getD d.name {}).vars
      for (v, t) in outputs do vars := vars.insert v t
      vars := vars.insert b.var storage
      for x in b.reads do vars := vars.insert x src
      for x in b.fills do vars := vars.insert x storage
      let mut separate := {}
      if let some k := b.resume then
        vars := vars.insert k.closure.fvarId (mapResult k.closure.type fun _ => ret)
        let prior := keys.getD k.name {}
        let mut localVars := prior.vars.insert k.captured storage
        for (x, _) in b.writes do localVars := localVars.insert x storage
        for x in k.results do localVars := localVars.insert x ret
        keys := keys.insert k.name { prior with vars := localVars, ret := some ret }
      else
        for (x, _) in b.writes do vars := vars.insert x storage
        separate := b.writes.foldl (fun m (x, _) => m.insert x arr)
          (Std.HashMap.ofList [(b.var, mkArr src), (outVar b.var, arr)])
      keys := keys.insert d.name { reads := b.reads, vars, separate, ret := some ret }
      for (g, l, _) in calls do
        let k := keys.getD g {}
        let t := mapResult l.type fun _ => ret
        keys := keys.insert g { k with vars := k.vars.insert l.fvarId t }
    unless changed do return resolved
  throwMsg "leaner: map buffer types did not converge"

where
  inferReads (readTypes : ReadTypes) (c : Code .pure) (b : Buffer) (src : Expr) : LeanM (Std.HashMap FVarId Expr) := do
    let vars := b.reads.foldl (fun m x => m.insert x src) ({} : Std.HashMap FVarId Expr)
    if src == anyExpr || b.resume.isSome || b.writes.all (fun (_, x) => vars.contains x) then return vars
    readTypes c { reads := b.reads, vars }

def reachable (roots : Array (Decl .pure)) (lookup : Name → LeanM (Option (Decl .pure))) : LeanM (Array (Decl .pure)) := do
  let mut group := roots
  let mut todo := roots.toList
  let mut seen : NameSet := roots.foldl (fun m d => m.insert d.name) {}
  while !todo.isEmpty do
    let current :: rest := todo | break
    todo := rest
    let .code c := current.value | continue
    for l in lets c do
      let .const g _ _ := l.value | continue
      if seen.contains g || (l.type.find? (· == natArr)).isNone || (Hpl.Prim.op? g).isSome then continue
      seen := seen.insert g
      let some callee ← lookup g | continue
      group := group.push callee
      todo := callee :: todo
  return group

def standaloneKeysWith (readTypes : ReadTypes) (d : Decl .pure) (lookup : Name → LeanM (Option (Decl .pure))) : LeanM KeyTypes := do
  let rec enclosing (name : Name) (callee : Decl .pure) (roots : Array (Decl .pure)) : LeanM (Array (Decl .pure)) := do
    unless callee.params.any (·.type.consumeMData == natArr) do return roots
    match name with
    | .anonymous => return roots
    | .str parent _ | .num parent _ =>
      if parent.isAnonymous then return roots
      let some host ← lookup parent | return roots
      let .code body := host.value | return roots
      unless (calls callee.name body #[]).any (fun args =>
          (callee.params.zip args).any fun (p, a) => (arrayTransfer? p a).isSome) do return roots
      enclosing parent host (roots.push host)
  let roots ← enclosing d.name d #[d]
  return (← keyTypesWith readTypes (← reachable roots lookup)).getD d.name {}

private def Buffer.canDropFills (b : Buffer) (c : Code .pure) : Bool :=
  let writes : Std.HashSet FVarId := .ofArray (b.writes.map Prod.fst)
  let other := Lcnf.mapLets (fun d k =>
    if writes.contains d.fvarId then
      match d.value with
      | .const g us args => .let { d with value := .const g us (args.set! 1 .erased) } k
      | _ => .let d k
    else .let d k) c
  let used := other.collectUsed
  !b.fills.any used.contains

private def rewrite (self : Name) (k : Nat) (S : Expr) (buffer : Buffer) (keep : Bool) (ty : Std.HashMap FVarId Expr)
    (fam : Std.HashSet FVarId) (sub : Std.HashMap FVarId FVarId) (c : Code .pure) (isT : Expr → Bool)
    (o : Option Out := none) (outs : Std.HashMap FVarId FVarId := {}) : Option (Code .pure) :=
  if (!keep || o.isSome) && !buffer.canDropFills c then none else
  let T := match o with | some o => o.T | none => S
  let arr := mkArr T
  Lcnf.walk (ρ := Std.HashSet FVarId × Std.HashMap FVarId FVarId × Std.HashMap FVarId FVarId) (γ := Option (Code .pure)) (fun (fam, sub, outs) c fc =>
    let sv (v : FVarId) := sub.getD v v
    match fc with
    | .let d k' =>
      match opOf d.value with
      | .uset us a i x =>
        let a := sv a
        if !fam.contains a then k' (fam, sub, outs) |>.map (.let d ·)
        else if buffer.fills.contains d.fvarId then
          if keep && o.isNone then (k' (fam.insert d.fvarId, sub, outs)).map
            (.let { d with type := arr, value := .const ``Array.uset us #[.erased, .fvar a, .fvar i, .fvar x, .erased] } ·)
          else k' (fam, sub.insert d.fvarId a, outs)
        else if !(ty[x]?.any isT) then none
        else match o with
        | some o =>
          if i != o.idx || outs[a]? != some o.out then none
          else (k' (fam.insert d.fvarId, sub, outs.insert d.fvarId d.fvarId)).map
            (.let { d with type := arr, value := .const ``Array.push us #[.erased, .fvar (outs.getD a a), .fvar x] } ·)
        | none => (k' (fam.insert d.fvarId, sub, outs)).map
          (.let { d with type := arr, value := .const ``Array.uset us #[.erased, .fvar a, .fvar i, .fvar x, .erased] } ·)
      | .uget us a i =>
        let replaced := sub.contains a
        let a := sv a
        if !fam.contains a then k' (fam, sub, outs) |>.map (.let d ·)
        else if replaced || o.any fun o => a != o.src || i != o.idx then none
        else (k' (fam, sub, outs)).map
          (.let { d with type := S, value := .const ``Array.uget us #[.erased, .fvar a, .fvar i, .erased] } ·)
      | .pair us t1 t2 a s =>
        if sub.contains a then none
        else if !fam.contains a then k' (fam, sub, outs) |>.map (.let d ·)
        else if (pairOf? arr d.type).isNone || (argFv? s).any (fam.contains ∘ sv) then none
        else (k' (fam.insert d.fvarId, sub, outs)).map
          (.let { d with type := resTy arr d.type, value := .const ``Prod.mk us #[t1, t2, .fvar (outs.getD a a), s] } ·)
      | .call g us as =>
        if g == self then
          match as[k]? >>= argFv? with
          | some a =>
            if sub.contains a || !fam.contains a then none
            else match o with
            | some o =>
              if !((as[o.ip]? >>= argFv?).any o.next.contains) || outs[a]? == some o.out then none
              else (k' (fam.insert d.fvarId, sub, outs.insert d.fvarId d.fvarId)).map
                (.let { d with type := resTy arr d.type, value := .const o.name us ((as.set! k (.fvar o.src)).push (.fvar (outs.getD a a))) } ·)
            | none => (k' (fam.insert d.fvarId, sub, outs)).map
              (.let { d with type := resTy arr d.type, value := .const g us (as.set! k (.fvar a)) } ·)
          | none => none
        else if as.any fun a => (argFv? a).any fun v => fam.contains (sv v) then none
        else (k' (fam, sub, outs)).map (.let d ·)
      | .other v =>
        let uses := match v with
          | .fvar f as => fam.contains (sv f) || as.any fun a => (argFv? a).any fun v => fam.contains (sv v)
          | .proj _ _ s => fam.contains (sv s)
          | _ => false
        if uses then none else (k' (fam, sub, outs)).map (.let d ·)
    | .ret v => if !sub.contains v && fam.contains v then some (.return (outs.getD v v)) else none
    | .cases cs alts =>
      if fam.contains (sv cs.discr) then none else
      (alts.mapM (m := Option) fun (a, k') => (k' (fam, sub, outs)).map (Lcnf.Alt.withCode a ·)).map fun alts =>
        .cases ⟨cs.typeName, resTy arr cs.resultType, cs.discr, alts⟩
    | .unreach t => some (.unreach (resTy arr t))
    | .jp jd b k' => (b (fam, sub, outs)).bind fun b =>
      (k' (fam, sub, outs)).map (.jp (.mk jd.fvarId jd.binderName jd.params (resTy arr jd.type) b) ·)
    | .jmp _ as => if as.any fun a => (argFv? a).any fun v => fam.contains (sv v) then none else some c
    | .fun .. => none) (fam, sub, outs) c

private def fixCalls (self : Name) (moved : Std.HashMap Name (Nat × Expr × Expr × Name)) (c : Code .pure) : Code .pure :=
  Lcnf.rewrite (fun _ fc => match fc with
    | .let d k =>
      match d.value with
      | .const g us as =>
        match (if g == self then none else moved[g]?) with
        | some (kk, arrT, resT, on) =>
          let n : FVarId := ⟨.str d.fvarId.name "_hpl_n"⟩
          let out : FVarId := ⟨.str d.fvarId.name "_hpl_out"⟩
          .let { fvarId := n, binderName := `_hpl_n, type := .const ``Nat [], value := .const ``Array.size us #[.erased, as[kk]!] } <|
            .let { fvarId := out, binderName := `_hpl_out, type := arrT, value := .const ``Array.mkEmpty us #[.erased, .fvar n] } <|
            .let { d with type := resT, value := .const on us (as.push (.fvar out)) } k
        | none => .let d k
      | _ => .let d k
    | fc@(.fun ..) | fc@(.jp ..) | fc@(.jmp ..) | fc@(.cases ..) | fc@(.ret _) | fc@(.unreach _) => fc.embed) c

private def renameCalls (r : Std.HashMap Name Name) (c : Code .pure) : Code .pure :=
  Lcnf.mapLets (fun d k => .let (match d.value with | .const g us as => (match r[g]? with | some g' => { d with value := .const g' us as } | none => d) | _ => d) k) c

private def unpeel (shaped : NameSet) (monos : Array (Decl .pure)) : Array (Decl .pure) × Std.HashMap Name Name :=
  let loops := monos.filter (shaped.contains ·.name)
  let asJp (d : Decl .pure) : Option (Code .pure) := match d.value with
    | .code c => some (.jp (.mk ⟨`_hpl_f⟩ `_hpl_f d.params d.type c) (.return ⟨`_hpl_f⟩))
    | _ => none
  let r : Std.HashMap Name Name := loops.foldl (init := {}) fun r a =>
    match loops.find? fun b => b.name != a.name && Hpl.Prim.hostedIn a.name b.name &&
        (match asJp a, asJp b with | some x, some y => x.alphaEqv y | _, _ => false) with
    | some b => r.insert a.name b.name
    | none => r
  (if r.isEmpty then monos else monos.map fun d =>
    match d.value with | .code c => if r.contains d.name then d else { d with value := .code (renameCalls r c) } | _ => d, r)

@[nospecialize] def retype {μ : Type → Type} [Monad μ] [MonadLiftT CoreM μ] (flat cell : Expr → μ Bool) (monos : Array (Decl .pure)) (fresh : Name → Name := id) :
    μ (Array (Decl .pure) × Array (Decl .pure) × NameSet × Std.HashMap Name Name) := do
  let shaped := loopNames monos
  let (monos, heads) := unpeel shaped monos
  let lookup (tys : Std.HashMap Name (Std.HashMap FVarId Expr)) (d : Decl .pure) (c : Code .pure) : μ (Std.HashMap FVarId Expr) :=
    match tys[d.name]? with
    | some t => pure t
    | none => liftM (types d c : CoreM (Std.HashMap FVarId Expr))
  let mut outTable : Std.HashMap Name Name := {}
  let mut tys := {}
  let mut out := monos
  let mut extra := #[]
  let mut inPlace : NameSet := {}
  let mut moved : Std.HashMap Name (Nat × Expr × Expr × Name) := {}
  for h : j in [0:monos.size] do
    let d := monos[j]
    let .code body := d.value | continue
    if !shaped.contains d.name then continue
    let ls := lets body
    let some buffer := bufferOf? d ls | continue
    let k := buffer.pos
    let bs := buffer.var
    let idx? := ls.findSome? fun l => match l.value with
      | .const g _ #[_, .fvar a, .fvar i, _] => if Hpl.Prim.op? g == some (.arr .arr .uget) && a == bs then some i else none
      | _ => none
    let ip? := idx?.bind fun i => d.params.findIdx? (·.fvarId == i)
    let mut elem : Option Expr := none
    let mut ok := true
    let mut zero := true
    for caller in monos do
      if caller.name == d.name || heads.contains caller.name then continue
      let .code c := caller.value | continue
      let sites := calls d.name c #[]
      if sites.isEmpty then continue
      let callerTypes ← lookup tys caller c
      tys := tys.insertIfNew caller.name callerTypes
      for as in sites do
        if as.size != d.params.size then ok := false
        match (as[k]? >>= argFv?).bind (callerTypes[·]?) with
        | some (Expr.app (Expr.const ``Array _) s) => if elem.any (· != s) then ok := false else elem := some s
        | _ => ok := false
        if (as[k]? >>= argFv?).any fun v => (lets c).any fun l => l.fvarId == v && (match l.value with | .const g .. => Hpl.Prim.op? g == some (.arr .arr .mkEmpty) | _ => false) then
          ok := false
        unless (ip?.bind (as[·]?) >>= argFv?).any fun v => (lets c).any fun l => l.fvarId == v && l.value matches .lit (.usize 0) do
          zero := false
    let some S := elem | continue
    if !ok then continue
    let flatS ← flat S
    let ty := buffer.reads.foldl (fun m x => m.insert x S) (← lookup tys d body)
    let arr := mkArr S
    let some stored := buffer.writes.mapM fun (_, x) => ty[x]? | continue
    let some T := stored[0]? | continue
    let byName : Std.HashMap Name (Decl .pure) := monos.foldl (fun m d => m.insert d.name d) {}
    let outs := (monos.foldl (init := #[]) fun acc m => if m.name == d.name then acc else match m.value with
      | .code c => (callLets d.name c #[]).foldl (fun a l => a ++ useTys byName m l.fvarId c) acc
      | _ => acc).filterMap fun t => match t with
        | .app (.const ``Array _) b => if t == natArr || (b.find? (·.isConstOf ``lcAny)).isSome then none else some b
        | _ => none
    let T0 := T
    let T := match outs[0]? with
      | some b => if outs.all (· == b) && (T.find? (·.isConstOf ``lcAny)).isSome && Shape.instOf T b then b else T
      | none => T
    let inT (t : Expr) : Bool := t == S || (T == S && t == T0)
    let outT (t : Expr) : Bool := t == T || t == T0
    if T == S || !stored.all (· == T) then
      if !flatS || heads.any (fun _ b => b == d.name) then continue
      let some body' := rewrite d.name k S buffer (← cell S) ty {bs} {} body inT | continue
      inPlace := inPlace.insert d.name
      out := out.set! j { d with
        params := d.params.set! k { d.params[k]! with type := arr }
        type := sig d.type k arr (resTy arr)
        value := .code body' }
    else
      let (some idx, some ip) := (idx?, ip?) | continue
      if !zero || T.isErased || !(flatS || (← flat T)) then continue
      let ones := ls.filterMap fun l => if l.value matches .lit (.usize 1) then some l.fvarId else none
      let next := ls.filterMap fun l => match l.value with
        | .const g _ #[.fvar a, .fvar b] => if Hpl.Prim.numOp? .usize g == some .add && a == idx && ones.contains b then some l.fvarId else none
        | _ => none
      let o := outVar bs
      let on := fresh (outName d.name)
      let some body' := rewrite d.name k S buffer false ty {bs} {} body outT (some { src := bs, out := o, idx, ip, T, next := .ofArray next, name := on }) (.ofList [(bs, o)]) | continue
      let arrT := mkArr T
      extra := extra.push { d with
        name := on
        params := (d.params.set! k { d.params[k]! with type := arr }).push { fvarId := o, binderName := `out, type := arrT, borrow := false }
        type := sig d.type k arr fun t => .forallE `out arrT (resTy arrT t) .default
        value := .code body' }
      moved := moved.insert d.name (k, arrT, resTy arrT (resultOf d.type), on)
      outTable := outTable.insert on d.name
  if moved.isEmpty then return (out, extra, inPlace, outTable)
  let fix (d : Decl .pure) : Decl .pure :=
    match d.value with | .code c => if heads.contains d.name then d else { d with value := .code (fixCalls d.name moved c) } | _ => d
  return (out.map fix, extra.map fix, inPlace, outTable)
where
  sig (t : Expr) (k : Nat) (arr : Expr) (r : Expr → Expr) : Expr :=
    match t, k with
    | .forallE n _ b bi, 0 => .forallE n arr (mapResult b r) bi
    | .forallE n d b bi, k + 1 => .forallE n d (sig b k arr r) bi
    | t, _ => mapResult t r
