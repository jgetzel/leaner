module

public import Hpl.Pass.Unique.Walk
import Gear.Graph
open Gear

public section

namespace Hpl.Unique

open Std

def observe (k : Obs) (x : Var) (v : Seen) : M Unit := modify fun s =>
  { s with seen := s.seen.alter (k, x) fun | some w => some (w.join v) | none => some v }

def Seen.ofSt : St → Seen
  | .uniq _ _ => .uniq none
  | .pend .. | .sh _ => .shared

def noteTgt (result x : Var) (s : St) : M Unit := observe (.tgt result) x (Seen.ofSt s)

def resolve (m : HashMap Var St) (busy : Var → Bool) (s : St) (fuel := m.size + 1) : St :=
  match s, fuel with
  | .pend p i sp fs o, fuel + 1 => match m.get? p with
    | some ps => match resolve m busy ps fuel with
      | .uniq _ _ => if busy p then .pend p i sp fs o else .uniq sp fs
      | _ => .sh o
    | none => .sh o
  | .pend _ _ _ _ o, 0 => .sh o
  | s, _ => s
termination_by fuel

private def stateOf (s : S) (x : Var) : St :=
  match s.st[x]? with
  | some st => st
  | none => .sh { id := .call, node := 0, what := reason!"x_{x} has no known state" }

def cur (x : Var) (busy : LiveSet) : M St := do
  let c ← read
  let s ← get
  return resolve s.st (fun p => busy.contains p || c.borrowed.contains p) (stateOf s x)

def linked (x : Var) : M St := do
  let s ← get
  return resolve s.st (fun _ => false) (stateOf s x)

structure ChildIndex where
  private mk ::
  children : HashMap Var VarSet

class PendingChildren where
  index? : Option ChildIndex

instance : PendingChildren := ⟨none⟩

private def pendingChildrenOf (ctx : Ctx) (m : HashMap Var St) (n : Nat) (body : Code) : PendingChildren × Walk.Spans :=
  let add (idx : HashMap Var VarSet) (p x : Var) := idx.alter p fun xs => some ((xs.getD {}).insert x)
  let record (idx : HashMap Var VarSet) (x : Var) (v : St) := match v with
    | .pend p .. => add idx p x
    | _ => idx
  let (children, spans) := Walk.scan (fun idx node => match node with
    | .let x _ _ (.proj (.obj _) y) _ | .let x _ _ (.field _ y) _ => add idx y.var x
    | .let x _ _ (.call g _) _ => match ctx.inferR.getD g none with
      | some v => record idx x v
      | none => idx
    | _ => catchall% idx) (m.fold record {}) n body
  (⟨some ⟨children⟩⟩, spans)

def indexedWalk (h : PendingChildren → Walk.Hooks Ctx S St) (n : Nat) (c : Code) : M Unit := do
  let (idx, spans) := pendingChildrenOf (← read) (← get).st n c
  (Walk.analysis (h idx) spans).run n c

section
variable [PendingChildren]

@[inline] private def foldFamily {α : Type} (p : Var) (m : HashMap Var St)
    (init : α) (f : α → Var → St → α) : α :=
  match PendingChildren.index? with
  | none => m.fold f init
  | some idx =>
    let a := match m[p]? with | some v => f init p v | none => init
    match idx.children[p]? with
    | none => a
    | some xs => xs.fold (init := a) fun a x =>
      if x == p then a else match m[x]? with | some v => f a x v | none => a

def demote (x : Var) (n : Nat) : M Unit := do
  let c ← read
  modify fun s => { s with st := foldFamily x s.st s.st fun m y v => match v with
    | .pend p _ _ _ _ => if p == x then m.insert y (.sh (org .field n reason!"{nm c y} is a field of {nm c x}, which is passed on at {site c n} while {nm c y} is still in use")) else m
    | _ => m }

def hasAlias (child p : Var) (i : Nat) (m : HashMap Var St) : Bool :=
  foldFamily p m false fun b y v => b || match v with
    | .pend q j _ _ _ => q == p && j == i && y != child
    | _ => false

def cutReaches : List Nat → List (Nat × St) → Bool
  | [], _ | [_], _ => true
  | i :: is, fs => match fs.lookup i with
    | some (.uniq _ gs) => cutReaches is gs
    | _ => false

def cutShort (path : List Nat) (m : HashMap Var St) (p : Var) : Bool :=
  match m.get? p with
  | some (.uniq _ fs) | some (.pend _ _ _ fs _) => !cutReaches path fs
  | _ => false

def shareUp (o : Origin) (child p : Var) (path : List Nat) : Nat → HashMap Var St → HashMap Var St
  | 0, m => m
  | fuel + 1, m =>
    let i := path.headD 0
    let alias := path.length > 1 && (hasAlias child p i m || cutShort path m p)
    let path := if alias then [i] else path
    let m' := foldFamily p m m fun acc y v => match v with
      | .uniq sp fs => if y == p then acc.insert y (.uniq sp (cutAt o path fs)) else acc
      | .pend q j sp fs o' => if y == p then acc.insert y (.pend q j sp (cutAt o path fs) o') else if q == p && j == i && (alias || y != child) then acc.insert y (.sh o) else acc
      | _ => acc
    match m.get? p with
    | some (.pend q j _ _ _) => shareUp o p q (j :: path) fuel m'
    | _ => m'

def shareField (x : Var) (o : Origin) : M Unit := do
  let some (.pend p i _ _ _) := (← get).st.get? x | pure ()
  modify fun s => { s with st := shareUp o x p [i] (s.st.size + 1) s.st }

def lenders (x : Var) : M (List Var) := do
  let m := (Scoped.base (← read)).lends
  let some ys := m[x]? | return []
  return (Graph.visit m (ys.map (·, ())) (lifo := true)).2.toList.reverse

def lentUse (n : Nat) (x : Var) : M Unit := do
  let c ← read
  for y in ← lenders x do
    if tracked c y then
      let o := { id := .alias, node := n, what := reason!"{nm c y} is lent to {nm c x}, which is used at an owned position at {site c n}", arg := nm c y }
      shareField y o
      demote y n
      setSt y (.sh o)

def consume (n : Nat) (x : Var) (liveAfter : Bool) (busy : LiveSet) : M St := do
  lentUse n x
  let c ← read
  if !tracked c x then return .uniq none []
  if c.tagged.contains x then return .uniq (some []) []
  if c.userBorrow.contains x then
    let msg := s!"{nm c x} is a user-written `@&` parameter but is used at an owned position at {site c n} (this costs an `inc`)"
    let fix : Diag.Fix := .remove c.d.name.toString (srcName c x) "@&"
    let v := some (s!"x_{x}", srcName c x)
    let d : Diag := { id := .ownedUse, fn := c.d.name, node := some n, severity := .note, var := v, msg, fix, other := some (toString (site c 0), s!"parameter {nm c x} declared `@&`") }
    modify fun s => { s with notes := s.notes.push d }
  let raw := (← get).st.get? x
  let s ← cur x busy
  let liveAfter := liveAfter || c.borrowed.contains x
  demote x n
  if let (some (.pend p i _ _ _), .uniq _ _, false) := (raw, s, liveAfter) then
    modify fun st => { st with st := foldFamily p st.st st.st fun m y v => match v with
      | .pend q j _ _ _ => if q == p && j == i && y != x then m.insert y (.sh (org .field n reason!"{nm c y} is field {i} of {nm c p}, which was moved out at {site c n}")) else m
      | _ => m }
  if raw matches some (.pend ..) then
    shareField x { id := .alias, node := n, what := reason!"{nm c x} is used at an owned position at {site c n} while its cell still holds it", arg := nm c x }
  match s with
  | .uniq sp fs =>
    if liveAfter then
      let o := { id := .alias, node := n, what := reason!"{nm c x} is used at an owned position at {site c n} while still live", arg := nm c x }
      setSt x (.sh o); return .sh o
    setSt x (.sh { id := .alias, node := n, what := reason!"{nm c x} was given away at {site c n}" })
    return .uniq sp fs
  | .pend _ _ _ _ o => setSt x (.sh o); return .sh o
  | .sh o => return .sh o

end

def secondRef (c : Ctx) (n : Nat) (o : Origin) (x : Var) (m : HashMap Var St) : HashMap Var St :=
  ((do shareField x o; demote x n; setSt x (.sh o) : M Unit).exec c { st := m }).2.st

end Hpl.Unique
