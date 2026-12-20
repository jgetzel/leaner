module

import Std.Data.HashMap.AdditionalOperations
import Hpl.Front.CodeKit
import Std.Data.TreeSet.Basic
import Gear.Graph
public import Hpl.Pass.Unique.Roots
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Front.Fresh
import Hpl.Pass.Fuse.Emit
import Hpl.Pass.RCTab
import Hpl.Pass.Operands
import Hpl.Pass.Take
import Hpl.Spec.Fuse
import Hpl.Front.Par
public import Hpl.Front.WalkP
import Hpl.Front.PrimSym
open Gear

public section

namespace Hpl.Late

open Std (HashMap HashSet)

private structure Fl where
  be : Bool := false
  con : Bool := false
  deriving BEq, Hashable, Inhabited

private def Fl.join (a b : Fl) : Fl := { be := a.be || b.be, con := a.con || b.con }
private def Fl.hc (a : Fl) : Bool := a.be || a.con

private inductive Step where
  | fld (i : Nat)
  | elem (i : Var)
  deriving BEq, Hashable, Ord, Inhabited

private structure Path where
  root : Var
  steps : List Step := []
  deriving BEq, Hashable, Ord, Inhabited

private structure Use where
  path : Path
  ex : Option Var := none
  deriving BEq, Hashable, Ord, Inhabited

private def stepLike : Step → Step → Bool
  | .fld i, .fld j => i == j
  | .elem _, .elem _ => true
  | _, _ => false

private def after : List Step → List Step → Option (List Step)
  | [], q => some q
  | a :: p, b :: q => if stepLike a b then after p q else none
  | _ :: _, [] => none

private def overlap (u v : Use) : Bool :=
  let inside (x y : Use) : Option Bool := (after x.path.steps y.path.steps).map fun rest =>
    match x.ex, rest with
    | some i, .elem j :: _ => i != j
    | _, _ => true
  u.path.root == v.path.root && match inside u v, inside v u with
    | some b, _ => b
    | none, some b => b
    | none, none => false

private inductive Fact where
  | params (f : Lean.Name)
  | result (f : Lean.Name)
  | field (i : Nat)
  | tag (t : Nat)
  deriving BEq, Hashable

private structure G where
  pfl : HashMap (Lean.Name × Nat) Fl := {}
  rfl : HashMap Lean.Name Fl := {}
  sites : HashMap (Nat × Nat) Fl := {}
  fields : HashMap Nat Fl := {}
  tags : HashSet Nat := {}
  notes : HashSet (Lean.Name × Var × Nat × Var) := {}

private structure Origin where
  path : Path
  entries : HashMap (Nat × Var) Nat := {}
  deriving Inhabited

private def Origin.step (o : Origin) (s : Step) : Origin :=
  { o with path := { o.path with steps := o.path.steps ++ [s] } }

private structure Value where
  flags : Fl := {}
  origin : Option Origin := none
  tag : Option Nat := none
  alias : Option Var := none
  deriving Inhabited

private abbrev Env := HashMap Var Value

private def Env.value (env : Env) (x : Var) : Value := env.getD x {}
private def Env.flOf (env : Env) (x : Var) : Fl := (env.value x).flags
private def Env.res (env : Env) (x : Var) : Var := (env.value x).alias.getD x
private def Env.origin (env : Env) (x : Var) : Origin := (env.value x).origin.getD { path := { root := x } }

private def Env.root (env : Env) (y : Var) (f : Fl) : Env :=
  if f.hc then env.insert y { flags := f, origin := some { path := { root := y } } } else env

private def Env.copy (env : Env) (y x : Var) : Env :=
  env.insert y { env.value x with alias := some (env.res x) }

private structure Scope where
  vars : List Var
  joins : HashSet JoinId := {}

private structure Block where
  params : List (Option Var)
  scope : Scope
  body : Code

private structure BodyInfo where
  blocks : HashMap JoinId Block := {}
  reads : HashSet Fact := {}
  hints : HashMap Var Ty := {}

private def BodyInfo.ofDecl (d : Decl) : BodyInfo :=
  ((Code.visitM (m := StateM BodyInfo) (ρ := Scope) {
    scope := {
      letK := fun s x _ _ => { s with vars := x :: s.vars }
      jpBody := fun s j ps _ => { vars := ps.map (·.1) ++ s.vars, joins := s.joins.insert j }
      jpK := fun s j _ _ => { s with joins := s.joins.insert j } }
    pre := fun s c => do
      match c with
      | .jp j ps _ b _ =>
        let blocks := (← get).blocks
        let reads := Fuse.countUses {} b
        let live := b.jumps.foldl (fun live (k, _) => match blocks[k]? with
          | some block => block.scope.vars.foldl (fun m x => m.insert x 1) live
          | none => live) reads
        let params := ps.map fun (x, _) => if live.contains x then some x else none
        let scope := { vars := s.vars.filter live.contains, joins := s.joins.insert j : Scope }
        let block := { params, scope, body := b : Block }
        modify fun i => { i with blocks := i.blocks.insert j block }
      | .let _ _ _ (.call f _) _ => modify fun i => { i with reads := i.reads.insert (.result f) }
      | .let _ _ _ (.proj (.obj f) _) _ => modify fun i => { i with reads := i.reads.insert (.field f) }
      | .cases _ alts _ => modify fun i => { i with reads := alts.foldl (fun r (t, _) => r.insert (.tag t)) i.reads }
      | _ => pure ()
      return true } { vars := d.params.map (·.1) } d.body).run { hints := d.hints }).2

private abbrev JoinState := JoinId × List (Fl × Option Nat × Var)

private structure Visit where
  state : Nat
  paths : List (Option Path)
  used : List Use
  deriving BEq, Hashable

private structure Run where
  facts : G
  changed : HashSet Fact := {}
  states : HashMap JoinState Nat := {}
  seen : HashSet Visit := {}
  todo : List (Block × Env × List Use) := []

private abbrev AM := ExceptT String (StateM Run)

private def joinP (f : Lean.Name) (j : Nat) (x : Fl) : AM Unit := modify fun s =>
  let o := s.facts.pfl.getD (f, j) {}
  let n := o.join x
  if n == o then s else { s with facts.pfl := s.facts.pfl.insert (f, j) n, changed := s.changed.insert (.params f) }

private def joinR (f : Lean.Name) (x : Fl) : AM Unit := modify fun s =>
  let o := s.facts.rfl.getD f {}
  let n := o.join x
  if n == o then s else { s with facts.rfl := s.facts.rfl.insert f n, changed := s.changed.insert (.result f) }

private def addSite (t i : Nat) (x : Fl) : AM Unit := modify fun s =>
  let o := s.facts.sites.getD (t, i) {}
  let n := o.join x
  if n == o then s else { s with
    facts.sites := s.facts.sites.insert (t, i) n
    facts.fields := s.facts.fields.insert i ((s.facts.fields.getD i {}).join x)
    changed := s.changed.insert (.field i) }

private def addTag (t : Nat) : AM Unit := modify fun s =>
  if s.facts.tags.contains t then s else { s with facts.tags := s.facts.tags.insert t, changed := s.changed.insert (.tag t) }

private structure Cx where
  decls : HashMap Lean.Name Decl
  exts : HashMap Lean.Name ExtFn
  fn : Decl
  first : Var
  ws : HashMap Var Ty
  facts : G
  blocks : HashMap JoinId Block

private def objHint : Option Ty → Bool
  | none | some .obj | some (.arr _) | some (.adt _) => true
  | some (.bool ..) | some (.u8 ..) | some (.u16 ..) | some (.u32 ..) | some (.u64 ..) | some (.usize ..) | some (.f64 ..) | some (.f32 ..) | some (.int ..) | some (.struct ..) | some (.sum ..) | some (.u128 ..) => false

private def usesIn (x : Var) (c : Code) : List (Option Var) := c.collect fun
  | .let y _ _ e _ => match e with
    | .ctor _ _ _ _ fs => (fs.filter (·.2.var == x)).map fun _ => some y
    | e => if (Expr.vars e).contains x then [none] else []
  | .jp .. => []
  | .jmp _ xs => if xs.any (·.var == x) then [none] else []
  | .cases y _ _ => if y.var == x then [none] else []
  | .ret y => if y.var == x then [none] else []
  | .inc y _ _ | .dec y _ => if y == x then [none] else []
  | .unreachable => []

private def boxedOnly (d : Decl) (ws : HashMap Var Ty) (y : Var) : Bool :=
  let us := usesIn y d.body
  !us.isEmpty && us.all fun
    | some z => match ws[z]? with
      | none | some .obj => true
      | some _ => false
    | none => false

private def consume (env : Env) (used : List Use) (x : Var) (ex : Option Var) (what : String) : AM (List Use) := do
  if !(env.flOf x).hc then return used
  let u : Use := { path := (env.origin x).path, ex := ex.map env.res }
  if used.any (overlap u) then throw s!"x_{x} may hold the hole and is used twice ({what})"
  return List.merge [u] used (fun a b => compare a b != .gt)

private def letStep (cx : Cx) (env : Env) (used : List Use) (y : Var) (e : Expr) : AM (Env × List Use) := do
  let fl := env.flOf
  if let .var x := e then return (env.copy y x, used)
  let hcs := (Expr.vars e).filter (fl · |>.hc)
  let some h := hcs.head? | return (env, used)
  match e with
  | .proj s x =>
    if (fl x).be then throw s!"x_{y} reads a field of x_{x}, which may be the hole"
    match s with
    | .obj i =>
      let f := match (env.value x).tag with
        | some t => cx.facts.sites.getD (t, i) {}
        | none => cx.facts.fields.getD i {}
      let o := (env.origin x).step (.fld i)
      return (if f.hc then env.insert y { flags := f, origin := some o } else env, used)
    | _ => return (env, used)
  | .ctor t _ _ _ fs =>
    let mut used := used
    for (s, f) in fs do
      let ff := fl f
      unless ff.hc do continue
      let .obj i := s | throw s!"x_{y} stores x_{f} in a scalar field"
      used ← consume env used f none s!"stored in x_{y}"
      if ff.be then
        unless objHint cx.ws[y]? || boxedOnly cx.fn cx.ws y do throw s!"x_{y} is a structure stored by value"
        unless objHint cx.ws[f.var]? do throw s!"x_{f} is stored by value"
        modify fun s => { s with facts.notes := s.facts.notes.insert (cx.fn.name, y, i, f) }
      addSite t i ff
    addTag t
    return (env.root y { con := true }, used)
  | .call g xs =>
    unless cx.decls.contains g do throw s!"x_{y} passes x_{h} to {g}, which hpl has no body for"
    let mut used := used
    for (x, j) in xs.zipIdx do
      if (fl x).hc then
        used ← consume env used x none s!"passed to {g}"
        joinP g j (fl x)
    return (env.root y (cx.facts.rfl.getD g {}), used)
  | .prim f xs =>
    let some ext := cx.exts[f]? | throw s!"x_{y}: no entry for {f}"
    let args := (xs.zip ext.params).filter (!·.2.erased) |>.map (·.1)
    let bad : AM (Env × List Use) := throw s!"x_{y} := {f} reads x_{h}, which may hold the hole"
    if ext.standardOp? == some (.propagateMark .arr) then
      match args with
      | [a, b] => if (fl a).be then bad else return (env.copy y b, used)
      | _ => bad
    else
    match ext.aop?, args with
    | some .size, [a] | some .usize, [a] => if (fl a).be then bad else return (env, used)
    | some .get!, [dflt, a, i] =>
      if (fl dflt).hc || (fl i).hc || (fl a).be then bad else
      let o := (env.origin a).step (.elem (env.res i))
      return (if (fl a).con then env.insert y { flags := { con := true }, origin := some o } else env, used)
    | some .get, [a, i] | some .uget, [a, i] =>
      if (fl i).hc || (fl a).be then bad else
      let o := (env.origin a).step (.elem (env.res i))
      return (if (fl a).con then env.insert y { flags := { con := true }, origin := some o } else env, used)
    | some .set!, [a, i, v] | some .set, [a, i, v] | some .uset, [a, i, v] =>
      if (fl v).be then throw s!"x_{y} stores x_{v}, which may be the hole, as an array element" else
      if (fl a).be || (fl i).hc then bad else
      let used ← consume env used v none s!"stored in x_{y}"
      let used ← consume env used a (some i) s!"written by x_{y}"
      return (env.root y { con := true }, used)
    | some .push, [a, v] =>
      if (fl v).be then throw s!"x_{y} stores x_{v}, which may be the hole, as an array element" else
      if (fl a).be then bad else
      let used ← consume env used v none s!"stored in x_{y}"
      let used ← consume env used a none s!"pushed to by x_{y}"
      return (env.root y { con := true }, used)
    | _, _ => bad
  | .lit .. | .var .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => throw s!"x_{y} reads x_{h}, which may hold the hole"
  | .op o _ => throw s!"x_{y} := {o.what} reads x_{h}, which may hold the hole"

private def canonical (first : Var) (bindings : List (Var × Var)) (env : Env) (used : List Use) :
    Env × List Use :=
  let index (x : Var) : StateM (HashMap Var Var) Var := modifyGet fun m =>
    match m[x]? with
    | some i => (i, m)
    | none => let i := first + m.size; (i, m.insert x i)
  let path (p : Path) : StateM (HashMap Var Var) Path := do
    let steps : List Step ← p.steps.mapM fun
      | .fld i => pure (.fld i)
      | .elem i => return .elem (← index i)
    return { p with steps }
  let run : StateM (HashMap Var Var) (Env × List Use) := do
    let aliases ← bindings.mapM fun (_, x) => index (env.res x)
    let mut next : Env := {}
    for ((p, x), a) in bindings.zip aliases do
      let v := env.value x
      let origin ← v.origin.mapM fun o => return { o with path := ← path o.path }
      next := next.insert p { v with alias := some a, origin }
    let used ← used.mapM fun u => return { path := ← path u.path, ex := ← u.ex.mapM index : Use }
    return (next, used.mergeSort fun a b => compare a b != .gt)
  (run.run {}).1

private def enter (first : Var) (j : JoinId) (b : Block) (xs : List Operand) (env : Env) (used : List Use) : AM Unit := do
  unless b.params.length == xs.length do throw s!"join point {j} has the wrong number of arguments"
  let args := (b.params.zip xs).filterMap fun (p, x) => p.map (·, x.var)
  let bindings := args ++ b.scope.vars.map (fun x => (x, x))
  unless bindings.any (fun (_, x) => (env.flOf x).hc) do return
  let (env', used) := canonical first bindings env used
  let vars := bindings.map (·.1)
  let state : JoinState := (j, vars.map fun x => ((env'.value x).flags, (env'.value x).tag, env'.res x))
  let s ← get
  let id := s.states.getD state s.states.size
  let key : Visit := ⟨id, vars.map (fun x => (env'.value x).origin.map (·.path)), used⟩
  if s.seen.contains key then return
  let mut env' := env'
  for x in vars do
    let v := env'.value x
    let some o := v.origin | continue
    let depth := o.path.steps.length
    if (o.entries[(id, x)]?).any (· < depth) then
      throw s!"join point {j} can follow an unbounded path from x_{o.path.root}"
    env' := env'.insert x { v with origin := some { o with entries := o.entries.insertIfNew (id, x) depth } }
  modify fun s => { s with states := s.states.insertIfNew state id, seen := s.seen.insert key, todo := (b, env', used) :: s.todo }

private def walkBlock (cx : Cx) (scope : HashSet JoinId) (env0 : Env) (used0 : List Use) (c : Code) : AM Unit :=
  Code.walk (ρ := Env × List Use × HashSet JoinId) (fun (env, used, scope) _ fc => match fc with
  | .let y _ _ e k => do
    let (env, used) ← letStep cx env used y e
    k (env, used, scope)
  | .jp j _ _ _ k => k (env, used, scope.insert j)
  | .jmp j xs => do
    unless scope.contains j do throw s!"a jump to join point {j}, not in scope"
    let some b := cx.blocks[j]? | throw s!"no body for join point {j}"
    enter cx.first j b xs env used
  | .cases x alts d => do
    let v := env.value x
    if v.flags.be then throw s!"a match on x_{x}, which may be the hole"
    for (t, a) in alts do
      let env' := if !v.flags.con then env else if cx.facts.tags.contains t then
        env.insert x { v with tag := some t } else env.insert x { v with flags := {}, origin := none }
      a (env', used, scope)
    if let some a := d then a (env, used, scope)
  | .ret x => do
    let f := env.flOf x
    if f.hc then
      let _ ← consume env used x none "returned"
      joinR cx.fn.name f
  | .unreachable => pure ()
  | .inc _ _ k | .dec _ k => k (env, used, scope)) (env0, used0, scope) c

private def walk (cx : Cx) (env : Env) : AM Unit := do
  walkBlock cx {} env [] cx.fn.body
  while true do
    let (b, env, used) :: todo := (← get).todo | break
    modify fun s => { s with todo }
    walkBlock cx b.scope.joins env used b.body

private inductive BlindError where
  | returnsHole
  | rejected (why : String)

private def analyse (decls : HashMap Lean.Name Decl) (exts : HashMap Lean.Name ExtFn) (skip : Lean.Name → Bool) (w : Lean.Name) (p : Nat) : Except BlindError G := do
  let some wd := decls[w]? | throw (.rejected s!"no body for {w}")
  let some pt := wd.formals[p]?.map (·.tl) | throw (.rejected "no such parameter")
  unless objHint pt.hint do throw (.rejected "the value is stored by value")
  let mut g : G := { pfl := ({} : HashMap _ _).insert (w, p) { be := true } }
  let mut todo : Std.TreeSet Lean.Name Lean.Name.quickCmp := ({} : Std.TreeSet _ _).insert w
  let mut indexed : HashMap Lean.Name BodyInfo := {}
  let mut readers : HashMap Fact (HashSet Lean.Name) := {}
  while true do
    let some f := todo.min? | break
    todo := todo.erase f
    let some d := decls[f]? | throw (.rejected s!"no body for {f}")
    if d.keepsBody || skip f then throw (.rejected s!"{f} keeps its body (Decl.keepsBody, or a region's final IR)")
    if !indexed.contains f then
      let info := BodyInfo.ofDecl d
      indexed := indexed.insert f info
      for k in info.reads do
        readers := readers.insert k ((readers.getD k {}).insert f)
    let info := indexed.getD f {}
    let env := d.params.zipIdx.foldl (fun (e : Env) ((x, _), j) => e.root x (g.pfl.getD (f, j) {})) {}
    let (r, s) := (walk { decls, exts, fn := d, first := d.firstVar, ws := info.hints, facts := g, blocks := info.blocks } env).run { facts := g }
    if let .error m := r then throw (.rejected s!"{f}: {m}")
    g := s.facts
    for k in s.changed do
      match k with
      | .params f => todo := todo.insert f
      | k =>
        for reader in readers.getD k {} do
          todo := todo.insert reader
  if (g.rfl.getD w {}).be then throw .returnsHole else pure g

def silentAOp : AOp → Bool
  | .size | .usize | .get | .uget | .set | .uset | .push | .pop | .swap | .replicate | .mkEmpty => true
  | _ => false

def silentExpr (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (e : Expr) : Bool :=
  Fuse.totalExpr tp e || match e with
    | .prim f _ => match exts[f]? with
      | some x => (match x.kind with | .standard c => Prim.total c | _ => false) || x.aop?.any silentAOp
      | none => false
    | _ => false

private def loudIn (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (decls : HashMap Lean.Name Decl) (c : Code) : Option String := c.find? fun
  | .let y _ _ e _ =>
    match e with
    | .call g _ => if decls.contains g then none else some s!"x_{y} calls {g}, which hpl has no body for"
    | _ => if silentExpr tp exts e then none else some s!"x_{y} may print or fail"
  | _ => none

private def ownWhy (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (decls : HashMap Lean.Name Decl) (div : Decl → Bool)
    (d : Decl) : Option String :=
  if div d then some s!"{d.name} may diverge" else (loudIn tp exts decls d.body).map (s!"{d.name}: " ++ ·)

def silents (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (decls : HashMap Lean.Name Decl) (div : Decl → Bool) :
    HashSet Lean.Name :=
  Graph.greatestClosed <| decls.filterMap fun _ d =>
    if (ownWhy tp exts decls div d).isSome then none else some d.body.callees

private def whyLoud (tp : HashSet Lean.Name) (exts : HashMap Lean.Name ExtFn) (decls : HashMap Lean.Name Decl) (div : Decl → Bool)
    (tot : HashSet Lean.Name) : Nat → Lean.Name → String
  | 0, w => s!"{w} calls a function that may"
  | n + 1, w =>
    match decls[w]? with
    | none => s!"hpl has no body for {w}"
    | some d => match ownWhy tp exts decls div d with
      | some m => m
      | none => match d.body.callees.find? (!tot.contains ·) with
        | some g => whyLoud tp exts decls div tot n g
        | none => s!"{w} reaches a function that may"

structure Key where
  w : Lean.Name
  p : Nat
  args : List (Option Var)
  deriving BEq, Hashable, Inhabited

private def Key.others (k : Key) : List Var := k.args.filterMap id

structure Flow where
  private mk ::
  preds : Graph Var
  succs : Graph Var
  reads : HashMap Var (List Var)
  rank : HashMap Var Nat

private structure Ctx where
  decls : HashMap Lean.Name Decl
  exts : HashMap Lean.Name ExtFn
  tp : HashSet Lean.Name
  tot : HashSet Lean.Name
  masks : HashMap Lean.Name (List Bool)
  div : Decl → Bool
  fn : Decl
  flow : Thunk Flow
  skip : Lean.Name → Bool

private def lateCallee (decls : HashMap Lean.Name Decl) (w : Lean.Name) (p : Nat) : Option Lean.Name := do
  let wd ← decls[w]?
  let objP (d : Decl) := (d.formals[p]?).any fun p => p.tl.lay == .obj && objHint p.tl.hint
  if objP wd then return w
  let (b, .lib) :: _ := wd.made | none
  let bd ← decls[b]?
  if objP bd && bd.params.length == wd.formals.length && bd.ret.lay == wd.ret.lay then return b else none

private def keysOf (cx : Ctx) (holes : HashSet Var) (e : Expr) : List Key :=
  match e with
  | .call w xs =>
    if xs.any (fun a => holes.contains a.var) then [] else
    match cx.decls[w]? with
    | some _ => (List.range xs.length).filterMap fun p =>
        if (lateCallee cx.decls w p).isSome then some { w, p, args := xs.zipIdx.map fun (x, j) => if j == p then none else some x.var } else none
    | none => []
  | _ => []

def siteOf (k : Key) : Expr → Option Operand
  | .call w xs =>
    if w != k.w || xs.length != k.args.length then none else
    if (xs.zip k.args).all (fun (x, a) => a.all (· == x.var)) then xs[k.p]? else none
  | _ => none

private def blocker (cx : Ctx) (k : Key) (x : Var) (e : Expr) : Option Reason :=
  if k.others.contains x then some (.definesArgument x)
  else if (Expr.vars e).any k.others.contains then some (.containerUsed x)
  else if silentExpr cx.tp cx.exts e || (match e with | .call g _ => cx.tot.contains g | _ => false) || cx.tot.contains k.w then none
  else some (.printOrder x (whyLoud cx.tp cx.exts cx.decls cx.div cx.tot 8 k.w))

private def cert (cx : Ctx) (holes : HashSet Var) (c : Code) : List Key := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let x _ _ e k =>
    let here := keysOf cx holes e
    here ++ (k ()).filter fun key => !here.contains key && (blocker cx key x e).isNone
  | .jp _ _ _ _ k => k ()
  | .cases x alts d =>
    match alts.map (·.2 ()) ++ d.toList.map (· ()) with
    | [] => []
    | c :: rest => c.filter fun key => !key.others.contains x.var && rest.all (·.contains key)
  | .jmp .. | .ret .. | .unreachable .. | .inc .. | .dec .. => []) () c

private def lates (k : Key) (c : Code) : List Var := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ e c => match siteOf k e with
    | some v => [v.var]
    | none => c ()
  | .jp _ _ _ _ c => c ()
  | .cases _ alts d => alts.flatMap (·.2 ()) ++ (d.map (· ())).getD []
  | .jmp .. | .ret .. | .unreachable .. | .inc .. | .dec .. => []) () c

private def owned (masks : HashMap Lean.Name (List Bool)) (e : Expr) : List Var :=
  e.foldrOperands [] fun x r acc => if r.consumes masks then x.var :: acc else acc

private def consumedBefore (cx : Ctx) (k : Key) (c : Code) : List Var := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ e c => if (siteOf k e).isSome then [] else owned cx.masks e ++ c ()
  | .jp _ _ _ _ c => c ()
  | .cases _ alts d => alts.flatMap (·.2 ()) ++ (d.map (· ())).getD []
  | .jmp .. | .ret .. | .unreachable .. | .inc .. | .dec .. => []) () c

private def readsIn (c : Code) : List (Var × List Var) := c.collect fun
  | .let y _ _ e _ => match e with | .call _ xs | .prim _ xs => [(y, xs.map (·.var))] | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => [] | .op _ xs => [(y, xs.map (·.var))]
  | _ => []

def Flow.ofCode (c : Code) : Flow := Id.run do
  let mut preds : Graph Var := {}
  let mut succs : Graph Var := {}
  for (xs, y) in Take.flows {} (fun _ => false) c do
    preds := preds.insert y (xs ++ preds.getD y [])
    for x in xs do succs := succs.insert x (y :: succs.getD x [])
  let mut rank : HashMap Var Nat := {}
  for comp in Graph.sccs preds [] do
    let n := rank.size + 1
    for x in comp do rank := rank.insert x n
  return { preds, succs, rank, reads := (readsIn c).foldl (fun m (x, xs) => m.insert x xs) {} }

def Flow.between (f : Flow) (others values : List Var) : HashSet Var := Id.run do
  let rank (x : Var) := f.rank.getD x 0
  let lo := others.foldl (fun n x => max n (rank x)) 0
  let hi := values.foldl (fun n x => max n (rank x)) 0
  if lo > hi then return {}
  let prior := Graph.reach f.preds values fun x => rank x < lo
  let mut reads := prior.fold (init := []) fun rs y => match f.reads[y]? with
    | some xs => (y, xs) :: rs
    | none => rs
  for o in others do
    if reads.isEmpty then return {}
    let above := if rank o == lo then Graph.reach f.succs [o] (!prior.contains ·)
      else Graph.reach f.succs [o] fun x => rank x > hi
    reads := reads.filter fun (_, xs) => xs.any above.contains
  return Graph.reach f.succs (reads.map (·.1)) (!prior.contains ·)

private def gains (cx : Ctx) (k : Key) (c : Code) : Option Var :=
  match consumedBefore cx k c with
  | [] => none
  | us => us.find? (cx.flow.get.between k.others (lates k c)).contains

def toFill (k : Key) (m h : Var) (c : Code) : Code := Code.walkP (ρ := Unit) (fun _ c fc => match fc with
  | .let y t ct e (c, fk) => match siteOf k e with
    | some v => .let y t false (.op (.late .fill) [Operand.of m, Operand.of h, v]) c
    | none => .let y t ct e (fk ())
  | .jp j ps jc (b, _) (_, fk) => .jp j ps jc b (fk ())
  | .cases x alts d => .cases x (alts.map fun pa => (pa.1, pa.2.2 ())) (d.map (·.2 ()))
  | .inc x n (_, fk) => .inc x n (fk ())
  | .dec x (_, fk) => .dec x (fk ())
  | .jmp .. | .ret .. | .unreachable .. => c) () c

private def siteTL (k : Key) (c : Code) : Option Place.TL := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ t _ e c => if (siteOf k e).isSome then some t else c ()
  | .jp _ _ _ _ c => c ()
  | .cases _ alts d => (alts.map (·.2 ()) ++ [d.bind (· ())]).findSome? id
  | .jmp .. | .ret .. | .unreachable .. | .inc .. | .dec .. => none) () c

private structure St where
  next : Var
  holes : HashSet Var := {}
  blind : HashMap (Lean.Name × Nat) (Except BlindError G) := {}
  used : HashSet (Lean.Name × Nat) := {}
  log : Array Event := #[]

private instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

private abbrev M := StateM St

private def blindOf (cx : Ctx) (w : Lean.Name) (p : Nat) : M (Except BlindError G) := do
  if let some r := (← get).blind[(w, p)]? then return r
  let r := analyse cx.decls cx.exts cx.skip w p
  modify fun s => { s with blind := s.blind.insert (w, p) r }
  return r

private def fillSites (cx : Ctx) (c0 : Code) : M (Array (Var × Place.TL × Expr) × Code) := do
    let mut c : Code := c0
    let mut pre : Array (Var × Place.TL × Expr) := #[]
    for k in cert cx (← get).holes c do
      let some u := gains cx k c | continue
      let wb := (lateCallee cx.decls k.w k.p).getD k.w
      let .ok _ ← blindOf cx wb k.p | continue
      let some wd := cx.decls[wb]? | continue
      let some param := wd.formals[k.p]?.map (·.tl) | continue
      let some site := siteTL k c | continue
      let h ← fresh
      modify fun s => { s with holes := s.holes.insert h }
      let m ← fresh
      modify fun s => { s with used := s.used.insert (wb, k.p),
                               log := s.log.push (.split cx.fn.name k.w u) }
      let hole := (Place.TL.stated param.key .obj).annotate param.annotation
      let ret := wd.ret.addHint site.annotation
      let ret := { ret with facts := { ret.facts with src := ret.facts.src <|> site.facts.src } }
      pre := pre.push (h, hole, .op (.late .hole) []) |>.push (m, ret, .call wb (k.args.map fun a => Operand.of (a.getD h)))
      c := toFill k m h c
    return (pre, c)

private def place (cx : Ctx) (c0 : Code) : M Code := Code.walk (ρ := Code) (fun cur _ fc => do
    let (pre, c) ← fillSites cx cur
    let c' ← match c, fc with
      | .let x t ct e k, .let _ _ _ _ fk => pure (.let x t ct e (← fk k))
      | .jp j ps jc b k, .jp _ _ _ fb fk => pure (.jp j ps jc (← fb b) (← fk k))
      | .cases x alts d, .cases _ falts fd => pure (.cases x (← (alts.zip falts).mapM fun (ta, fa) => return (ta.1, ← fa.2 ta.2)) (← match d, fd with | some a, some fa => some <$> fa a | _, _ => pure none))
      | .inc x n k, .inc _ _ fk => pure (.inc x n (← fk k))
      | .dec x k, .dec _ fk => pure (.dec x (← fk k))
      | o, _ => pure o
    return Code.wrapPlainArr pre c') c0 c0

private def matchesOn (x : Var) (c : Code) : Bool := c.any fun
  | .cases y _ _ => y.var == x
  | _ => false

private def structural (cx : Ctx) (k : Key) : Bool :=
  match cx.decls[(lateCallee cx.decls k.w k.p).getD k.w]? with
  | some wd => (wd.formals[k.p]?).any fun p => matchesOn p.x wd.body
  | none => false

private def kept (cx : Ctx) (stack0 : List (Var × Expr)) (c : Code) : M Unit := Code.walk (ρ := List (Var × Expr)) (fun stack _ fc => match fc with
  | .let y _ _ e c => do
    for k in keysOf cx (← get).holes e do
      let some v := siteOf k e | continue
      if structural cx k then continue
      let wb := (lateCallee cx.decls k.w k.p).getD k.w
      if stack.isEmpty then continue
      let possible := cx.flow.get.between k.others [v.var]
      if possible.isEmpty then continue
      let some n := stack.findIdx? (fun (_, e') => (owned cx.masks e').any possible.contains) | continue
      let some (u, _) := stack[n]? | continue
      let why : Reason ← match ← blindOf cx wb k.p with
        | .error .returnsHole => continue
        | .error (.rejected m) => pure (.notBlind m)
        | .ok _ => pure <| ((stack.take (n + 1)).findSome? fun pa => blocker cx k pa.1 pa.2).getD (.notCertain u)
      modify fun s => { s with log := s.log.push (.kept cx.fn.name k.w why) }
      break
    c ((y, e) :: stack)
  | .jp _ _ _ b c => do b stack; c stack
  | .cases _ alts d => do
    for pa1 in alts do pa1.2 stack
    if let some a := d then a stack
  | .jmp .. | .ret .. | .unreachable .. | .inc .. | .dec .. => pure ()) stack0 c

private def addNotes (ns : List (Var × Nat × Var)) (fresh : M Var) (c : Code) : M Code := Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ y t ct e _ k => match e with
  | .ctor .. => do
    let k ← k
    let mine := (ns.filter (·.1 == y)).mergeSort fun (_, i, x) (_, j, z) => i < j || (i == j && x ≤ z)
    if mine.isEmpty then return .let y t ct e k
    let y0 ← fresh
    let mut cur := y0
    let mut acc : Array (Var × Place.TL × Bool × Expr) := #[(y0, t, ct, e)]
    for (_, i, _) in mine do
      let li ← fresh
      let nx ← if cur == y0 && mine.length == 1 then pure y else fresh
      acc := acc.push (li, Place.TL.usize, false, .lit (.int .usize i)) |>.push (nx, t, false, .op (.late .note) [Operand.of cur, Operand.of li])
      cur := nx
    let acc' := if cur == y then acc else acc.push (y, t, false, .var (Operand.of cur))
    return acc'.foldr (fun (x, t, m, e) c => .let x t m e c) k
  | _ => return .let y t ct e (← k) }) () c

def program (ix : PassCache.Facts.Index) (p : Program) (skip : Lean.Name → Bool) : Program × Array Event :=
  let div := ix.declMayDiverge
  let total := ix.total
  Id.run do
    let decls : HashMap Lean.Name Decl := p.declMap
    let exts : HashMap Lean.Name ExtFn := p.extMap
    let tp := Fuse.totalPrims p.exts total
    let tot := silents tp exts decls div
    let masks := RC.masksOf p
    let mut blind : HashMap (Lean.Name × Nat) (Except BlindError G) := {}
    let mut used : HashSet (Lean.Name × Nat) := {}
    let mut log : Array Event := #[]
    let mut out : HashMap Lean.Name Decl := decls
    for d in p.decls do
      if d.keepsBody || skip d.name then continue
      let cx : Ctx := { decls, exts, tp, tot, masks, div, fn := d, flow := Thunk.mk fun _ => Flow.ofCode d.body, skip }
      let st0 : St := { next := Decl.firstVar d, blind }
      let (body, st) := (do let b ← place cx d.body; kept cx [] b; pure b).run st0
      blind := st.blind; used := used.union st.used; log := log ++ st.log
      if st.used.isEmpty then continue
      out := out.insert d.name { d with body }
    if used.isEmpty then return (p, log)
    let notes : HashSet (Lean.Name × Var × Nat × Var) := used.fold (fun s k => match (blind[k]? : Option (Except BlindError G)) with
      | some (Except.ok g) => s.union g.notes
      | _ => s) {}
    let byFn : HashMap Lean.Name (List (Var × Nat × Var)) := notes.fold (fun m (f, y, i, u) => m.insert f ((y, i, u) :: m.getD f [])) {}
    for (f, ns) in byFn.toList do
      let some d := out[f]? | continue
      let (body, _) := (addNotes ns fresh d.body).run { next := Decl.firstVar d }
      out := out.insert f { d with body }
    let decls := p.decls.map fun d => out.getD d.name d
    return (p.withDecls decls, log)

end Hpl.Late

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def late : Pass Unit Unit {} {} where
  name := "late"
  Params := PassCache.Facts.Index
  params c _ := c.facts.index
  enabled c := !c.flags.off .late
  finish := .snapS
  run ix _ p := return (.out (← reported .late (Late.program ix p (Unique.checkedFns p).contains)), ())

end Hpl.Pipeline.Passes
