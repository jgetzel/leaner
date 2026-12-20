module

public import Hpl.Front.IR.Decl
import Std.Data.TreeMap.Basic
import Std.Data.TreeSet.Basic

public section

namespace Hpl.Reuse

open Std (HashMap HashSet TreeMap TreeSet)

private inductive Demand where
  | once
  | release (owner : Var) (read : List Nat) (reset : Bool)
  | blocked
  deriving Inhabited

private abbrev Uses := HashMap Var Demand

private def mergeUses (a b : Uses) : Uses :=
  let m := a.fold (init := {}) fun (m : Uses) x u =>
    let use := match u, b[x]? with
      | .once, some .once => Demand.once
      | .release y is r, some (.release z js t) =>
        if y == z then .release y (is ++ js.filter (!is.contains ·)) (r || t) else .blocked
      | _, _ => .blocked
    m.insert x use
  b.fold (fun m x _ => m.insertIfNew x .blocked) m

private def note (us : Uses) (x : Var) (u : Demand) : Uses :=
  us.insert x (if us.contains x then .blocked else u)

private def observe (us : Uses) (root y : Var) (slot : Option Nat) : Uses :=
  match us[root]? with
  | some (.release z is r) =>
    if z == y then us.insert root (.release y (slot.toList ++ is) r) else us.insert root .blocked
  | _ => us.insert root .blocked

private structure Join where
  free : Uses
  params : List Demand

private structure Scope where
  roots : TreeMap Var Var := {}
  localRoots : TreeSet Var := {}
  seen : TreeMap Var (List (Nat × Var)) := {}
  fields : TreeMap Var (Var × Nat) := {}
  joins : HashMap JoinId Join := {}

private def Scope.root (s : Scope) (x : Var) : Var := s.roots.getD x x

private def Scope.enter (s : Scope) (x : Var) (e : Expr) (ys : List Var) : Scope :=
  let fields := ys.foldl (·.erase ·) s.fields
  match e with
  | .field _ a | .vfield _ _ a => { s with fields, roots := s.roots.insert x (s.root a) }
  | .proj (.obj i) p =>
    let r := s.root p
    let seen := s.seen.getD r []
    match seen.lookup i with
    | some y => { s with fields := fields.erase y, roots := s.roots.insert x y }
    | none =>
      let fields := if s.localRoots.contains r then fields.insert x (p.var, i) else fields
      { s with fields, seen := s.seen.insert r ((i, x) :: seen), localRoots := s.localRoots.insert x }
  | _ => catchall% { s with fields, localRoots := s.localRoots.insert x }

private def Scope.readExpr (s : Scope) (us : Uses) (t : Place.TL) (e : Expr) (ys : List Var) : Uses :=
  match e with
  | .field .. | .vfield .. => us
  | .proj slot p => observe us (s.root p) p (match slot with | .obj i => some i | _ => none)
  | .reset _ p mv =>
    let kept := t.facts.inPlace.filterMap fun (slot, y) => match slot with
      | .obj i => if us.contains (s.root y) then some i else none
      | _ => none
    let us := note us (s.root p) (.release p (kept ++ mv.map (·.1)) true)
    mv.foldl (fun m (_, y) => m.insert (s.root y) .blocked) us
  | _ => catchall% ys.foldl (fun m y => note m (s.root y) .once) us

private def Scope.jump (s : Scope) (j : JoinId) (xs : List Operand) : Option Uses := do
  let join ← s.joins[j]?
  guard (xs.length == join.params.length)
  return (xs.zip join.params).foldl (fun us (x, u) =>
    note us (s.root x) (match u with
      | .release _ is r => .release x is r
      | .once | .blocked => u)) join.free

private def joinInfo (ps : List (Var × Place.TL)) (counts : List Nat) (us : Uses) : Join :=
  let params := (ps.zip counts).map fun ((x, _), n) =>
    if n != 1 then Demand.blocked else match us[x]? with
      | some (.release y is r) => if x == y then .release x is r else .blocked
      | some .once => .once
      | some .blocked | none => .blocked
  { params, free := ps.foldl (fun m (x, _) => m.erase x) us }

private abbrev Sites := HashMap Var (Option (Var × Nat))

private def Scope.transfer (s : Scope) (x : Var) (n : Nat) (after : Option Uses) : Option (Var × Nat) := do
  guard (n == 1)
  let (p, i) ← s.fields[x]?
  let us ← after
  let .once ← us[x]? | none
  let .release y is true ← us[s.root p]? | none
  guard (y == p && !is.contains i)
  return (p, i)

private def analyze (s : Scope) (c : Code) : StateM Sites (Option Uses) :=
  Code.walk (fun s _ fc => match fc with
    | .let x t _ e k => do
      let ys := Expr.vars e
      let after ← k (s.enter x e ys)
      return after.map fun us => s.readExpr (us.erase x) t e ys
    | .inc x n k => do
      let after ← k { s with fields := s.fields.erase x }
      let site := s.transfer x n after
      modify fun m => m.insert x (if m.getD x site == site then site else none)
      return after.map (·.insert (s.root x) .blocked)
    | .dec x k => do
      let after ← k { s with fields := s.fields.erase x }
      return after.map fun us => note us (s.root x) (.release x [] false)
    | .jp j ps ct b k => do
      let lenders := ct.params.flatMap fun (_, src) => match src with | .lent ls => ls | _ => []
      let localRoots := (ps.zip ct.counts).foldl (init := {}) fun (a : TreeSet Var) ((x, _), n) =>
        if n == 1 && !lenders.contains x then a.insert x else a
      let body ← b { s with localRoots, fields := {} }
      let joins := match body with
        | some us => s.joins.insert j (joinInfo ps ct.counts us)
        | none => s.joins.erase j
      k { s with joins }
    | .jmp j xs => pure (s.jump j xs)
    | .cases x alts d => do
      let arms ← (alts.map (·.2) ++ d.toList).mapM (· s)
      let a :: rest := arms | return none
      let us := rest.foldl (fun m u => do return mergeUses (← m) (← u)) a
      return us.map fun m => observe m (s.root x) x none
    | .ret x => pure (some (({} : Uses).insert (s.root x) .once))
    | .unreachable => pure none) s c

def fieldTransfers (d : Decl) : HashMap Var (Var × Nat) :=
  if !d.body.any (fun | .let _ _ _ (.reset ..) _ => true | _ => false) then {} else
  let (count, vars) := d.foldBinders (fun (n, xs) x _ => (n + 1, xs.insert x)) (0, ({} : HashSet Var))
  if vars.size != count then {} else
  let localRoots := TreeSet.ofList (d.formals.filterMap fun p => if p.borrowed || p.lent then none else some p.x)
  let sites := (analyze { localRoots } d.body).run {} |>.2
  sites.fold (fun m x a => a.elim m (m.insert x)) {}

end Hpl.Reuse
