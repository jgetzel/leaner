module

public import Hpl.Front.IRUtil
import Hpl.Front.Analysis
import Hpl.Front.PrimSym
import Gear.Graph

namespace Hpl.Bounds

open Std (HashMap HashSet)

public structure Access where
  checked : Lean.Name
  proven : Lean.Name
  sizeFn : Lean.Name
  arity : Nat
  owner : Nat
  index : Nat
  other : List Nat
  keep : List Nat
  fallback : Option Nat

public def Access.indices (a : Access) : List Nat := a.index :: a.other

private def access? (r : Prim.Row) : Option Access := do
  let (op, size, container, index) ← match r.op with
    | .arr c op => do
      let proven ← match op with
        | .get! => some AOp.get
        | .getBor! => some AOp.getBor
        | .set! => some AOp.set
        | .swapIfInBounds => some AOp.swap
        | _ => catchall% none
      pure (PrimOp.arr c proven, PrimOp.arr c .size, Prim.Role.arr, Prim.Role.idx)
    | .str op => do pure (PrimOp.str (← op.fast?), PrimOp.str .byteSize, Prim.Role.str, Prim.Role.pos)
    | _ => catchall% none
  let target ← Prim.rows.find? (·.op == op)
  let other := (r.arg? .idx2).toList
  let kept := r.roles.filter (· != .dflt)
  guard (target.roles == kept ++ List.replicate (other.length + 1) .prf)
  let keep := r.roles.zipIdx.filterMap fun (role, i) => if role == .dflt then none else some i
  return {
    checked := r.name, proven := target.name, sizeFn := ← Prim.nameOf? size, arity := r.roles.length,
    owner := ← r.arg? container, index := ← r.arg? index, other, keep, fallback := r.arg? .dflt }

public def accesses : List Access := Prim.externRows.filterMap access?

public def Access.withProof (a : Access) (args : List Operand) (proof : Var) : Expr :=
  .prim a.proven (args ++ List.replicate a.indices.length (.of proof))

public def Access.apply (a : Access) (args : List Operand) (proof : Var) : Expr :=
  a.withProof (a.keep.filterMap (args[·]?)) proof

public def preserving : List (Lean.Name × Nat) :=
  Prim.table (· matches .arr _ .set! | .arr _ .set | .arr _ .uset | .arr _ .swap | .arr _ .swapIfInBounds)
    fun r => (r.arg? .arr).map (r.name, ·)

private inductive Term where
  | value (x : Var)
  | size (fn : Lean.Name) (owner : Var)
  deriving DecidableEq, Hashable

private structure Scope where
  order : Gear.Graph (Term × Bool) := {}
  tests : HashMap Var (ArithOp × Term × Term) := {}
  aliases : HashMap Var Var := {}

private def Scope.root (s : Scope) (x : Var) : Var := s.aliases.getD x x

private def Scope.relate (s : Scope) (a b : Term) (strict : Bool) : Scope :=
  let order := s.order.insert (a, false) ((b, strict) :: s.order.getD (a, false) [])
  { s with order := order.insert (a, true) ((b, true) :: order.getD (a, true) []) }

private def Scope.equal (s : Scope) (a b : Term) : Scope :=
  (s.relate a b false).relate b a false

private def Scope.learn (s : Scope) (x : Operand) (tag : Nat) : Scope := Id.run do
  if x.cast.isSome then return s
  let some (op, a, b) := s.tests[s.root x.var]? | return s
  return match op, tag with
    | .lt, 1 => s.relate a b true
    | .le, 0 => s.relate b a true
    | .lt, 0 => s.relate b a false
    | .le, 1 => s.relate a b false
    | .eq, 1 => s.equal a b
    | _, _ => catchall% s

private def Scope.proves (s : Scope) (a : Access) (args : List Operand) : Bool := Id.run do
  if s.order.isEmpty || args.length != a.arity then return false
  let some owner := args[a.owner]? | return false
  if owner.cast.isSome then return false
  let target := (Term.size a.sizeFn (s.root owner.var), true)
  return a.indices.all fun i => args[i]?.any fun arg =>
    arg.cast.isNone && (s.order.reach [(.value (s.root arg.var), false)]).contains target

private abbrev Rows := HashMap Lean.Name Prim.Row

private def Scope.bind (s : Scope) (rows : Rows) (x : Var) (e : Expr) : Scope := Id.run do
  let test (op : ArithOp) (a b : Term) := { s with tests := s.tests.insert x (op, a, b) }
  let val (y : Operand) := Term.value (s.root y.var)
  if let .var y := e then
    return if y.cast.isNone then { s with aliases := s.aliases.insert x (s.root y.var) } else s
  if let .natCmp op a b _ := e then
    return if a.cast.isNone && b.cast.isNone then test op (val a) (val b) else s
  let .prim f args := e | return s
  let some row := rows[f]? | return s
  if args.length != row.roles.length || args.any (·.cast.isSome) then return s
  let get (role : Prim.Role) := (row.arg? role).bind (args[·]?)
  match row.op with
  | .arr c op =>
    unless op == .size || (preserving.lookup f).isSome do return s
    let some a := get .arr | return s
    let some measure := Prim.nameOf? (.arr c .size) | return s
    let n := Term.size measure (s.root a.var)
    if op == .size then return s.equal (.value x) n
    return s.equal (.size measure x) n
  | .str op =>
    let some a := get .str | return s
    let some measure := Prim.nameOf? (.str .byteSize) | return s
    let n := Term.size measure (s.root a.var)
    if op == .byteSize then return s.equal (.value x) n
    if op == .atEnd then
      let some i := get .pos | return s
      return test .le n (val i)
    return s
  | .num .nat op =>
    let [a, b] := args | return s
    return match op with
      | .decLt => test .lt (val a) (val b)
      | .decLe => test .le (val a) (val b)
      | .decEq => test .eq (val a) (val b)
      | .sub => s.relate (.value x) (val a) false
      | .add => (s.relate (val a) (.value x) false).relate (val b) (.value x) false
      | _ => catchall% s
  | _ => catchall% return s

private def Scope.meet (a b : Scope) : Scope :=
  { aliases := a.aliases.filter fun x v => b.aliases[x]? == some v
    tests := a.tests.filter fun x v => b.tests[x]? == some v
    order := a.order.fold (init := {}) fun g x ys =>
      let common := ys.filter (b.order.getD x []).contains
      if common.isEmpty then g else g.insert x common }

private def Scope.jump (s : Scope) (ps : List (Var × Place.TL)) (args : List Operand) : Scope :=
  { s with aliases := (ps.zip args).foldl (fun m ((p, _), arg) =>
      if arg.cast.isNone then m.insert p (s.root arg.var) else m) s.aliases }

private structure State where
  next : Nat
  log : Array String := #[]

private abbrev Jumps := List (Scope × List Operand)

private def rewrite (rows : Rows) (available : HashMap Lean.Name Access) (decl : Lean.Name)
    (loops : HashSet JoinId) : Analysis (Analysis.T (StateM State) Jumps) Scope Jumps Code where
  node s c fc := match fc with
    | .let x t ct e (_, k) => do
      let next := s.bind rows x e
      let .prim f args := e | return .let x t ct e (← k next)
      let some op := available[f]? | return .let x t ct e (← k next)
      unless s.proves op args do return .let x t ct e (← k next)
      let h := (← getThe State).next
      modifyThe State fun st => { next := h + 1, log := st.log.push s!"narrow\t{decl}\tx_{x}\t{f}\tnarrowed\tindex below {op.sizeFn}: {op.proven}" }
      return .let h .erased false (.lit .erased) (.let x t ct (op.apply args h) (← k next))
    | .cases x alts d => do
      let other := match alts.map (·.1) with
        | [0] => s.learn x 1
        | [1] => s.learn x 0
        | _ => s
      return .cases x (← alts.mapM fun (i, _, k) => do pure (i, ← k (s.learn x i))) (← d.mapM (·.2 other))
    | .inc x n (_, k) => do return .inc x n (← k s)
    | .dec x (_, k) => do return .dec x (← k s)
    | .jp .. | .jmp .. | .ret .. | .unreachable => pure c
  jump s j args old := pure (some ((s, args) :: old.getD []), .jmp j args)
  jp := Analysis.once (fun s p _ js =>
      let entry := if loops.contains p.j then s else
        match (js.getD []).map (fun (ctx, args) => ctx.jump p.ps args) with
        | [] => s
        | first :: rest => rest.foldl Scope.meet first
      pure (some entry))
    (fun _ p k b => pure (.jp p.j p.ps p.ct (b.getD p.body) k))

public def introduced : List Lean.Name := (accesses.map (·.proven)).eraseDups

public def lower (p : Program) (exts : List ExtFn) : Program × Array String := Id.run do
  let rows := (p.addExtDefaults exts).exts.foldl (init := ({} : Rows)) fun m e => Id.run do
    let some r := Prim.row? e.name | return m
    let .standard sym := e.kind | return m.erase e.name
    if r.op.sym? != some sym || r.roles.length != e.params.length then return m.erase e.name
    if (r.roles.zip e.params).any (fun (role, p) => p.erased != (role matches .ty | .prf)) then return m.erase e.name
    return m.insert e.name r
  let available := accesses.foldl (init := ({} : HashMap Lean.Name Access)) fun m a =>
    if rows.contains a.checked && rows.contains a.proven then m.insert a.checked a else m
  if available.isEmpty then return (p, #[])
  let mut log := #[]
  let mut decls := #[]
  for d in p.decls do
    unless d.body.any (fun | .let _ _ _ (.prim f _) _ => available.contains f | _ => false) do
      decls := decls.push d
      continue
    let (body, st) := ((rewrite rows available d.name d.body.recursiveJps).eval {} d.body).run { next := d.firstVar }
    decls := decls.push { d with body }
    log := log ++ st.log
  return (p.withDecls decls.toList, log)

end Hpl.Bounds
