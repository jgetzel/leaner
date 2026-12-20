module

public import Hpl.Front.IRUtil
public import Hpl.Pass.PassTypes
public import Hpl.Front.Analysis
import Gear.Fix
import Gear.Graph
import Hpl.Pass.VersionBase
import Hpl.Front.PrimSym
import Gear.Dedup
import Hpl.Pass.Narrow.Spec
open Gear

public section

namespace Hpl.Narrow
open Hpl.Version (slowName)

inductive Sum where
  | top | nat (needs : List Entry := []) | unk
  | ctor (fs : List Bool) (rs : List (Nat × Nat) := []) (needs : List Entry := [])
  deriving BEq, Inhabited

def Sum.comb : Sum → Sum → Sum
  | .top, s | s, .top => s
  | .nat a, .nat _ => .nat a
  | .ctor a ra na, .ctor b rb _ => if a.length == b.length then .ctor (a.zip b |>.map fun (x, y) => x && y) (ra.filter rb.contains) na else .unk
  | _, _ => .unk

def Sum.field : Sum → Nat → Bool
  | .top, _ => true
  | .ctor fs _ _, i => fs.getD i false
  | _, _ => false

structure Facts (α β : Type) [BEq α] [Hashable α] where
  private mk ::
  entries : Lean.PersistentHashMap α β
  writes : List α
  count : Nat

namespace Facts

variable {α β σ : Type} [BEq α] [Hashable α]

def empty : Facts α β := ⟨{}, [], 0⟩

instance : EmptyCollection (Facts α β) := ⟨empty⟩

@[inline] def insert (m : Facts α β) (x : α) (v : β) : Facts α β :=
  ⟨m.entries.insert x v, x :: m.writes, m.count + 1⟩

@[inline] def erase (m : Facts α β) (x : α) : Facts α β :=
  ⟨m.entries.erase x, x :: m.writes, m.count + 1⟩

instance : Singleton (α × β) (Facts α β) := ⟨fun (x, v) => (∅ : Facts α β).insert x v⟩
instance : Insert (α × β) (Facts α β) := ⟨fun (x, v) m => m.insert x v⟩

instance : Coe (Std.HashMap α β) (Facts α β) := ⟨fun m => m.fold (init := {}) fun a k v => a.insert k v⟩

instance : GetElem? (Facts α β) α β (fun m x => (m.entries.find? x).isSome) where
  getElem m x h := (m.entries.find? x).get h
  getElem? m x := if m.count == 0 then none else m.entries.find? x

@[inline] def getD (m : Facts α β) (x : α) (v : β) : β := if m.count == 0 then v else m.entries.findD x v

@[inline] def isEmpty (m : Facts α β) : Bool := m.count == 0 || m.entries.isEmpty

@[inline] def contains (m : Facts α β) (x : α) : Bool := m.count != 0 && m.entries.contains x

@[inline] def fold (m : Facts α β) (f : σ → α → β → σ) (init : σ) : σ := if m.count == 0 then init else m.entries.foldl f init

def keys (m : Facts α β) : List α := m.fold (init := []) fun l k _ => k :: l

private def writesSince (m base : Facts α β) (acc : List α) : List α :=
  let rec collect : Nat → List α → List α → List α
    | 0, _, acc | _, [], acc => acc
    | i+1, x :: xs, acc => collect i xs (x :: acc)
  collect (m.count - base.count) m.writes acc

private def meetSince [BEq β] (a b base : Facts α β) (combine : β → β → Option β) : Facts α β × List α := Id.run do
  if a.count == 0 || (a.count == base.count && b.count == base.count) then return (a, [])
  if b.count == 0 then return (b, a.writes)
  let mut m := base
  let mut dirty := []
  let changed := if base.count == 0 then a.writes else a.writesSince base (b.writesSince base [])
  for x in changed do
    let v := a[x]?
    let w := v.bind fun y => b[x]?.bind (combine y)
    if v != w then dirty := x :: dirty
    if m[x]? != w then m := match w with
      | some z => m.insert x z
      | none => m.erase x
  return (m, dirty)

def agreeSince [BEq β] (a b base : Facts α β) : Facts α β :=
  (a.meetSince b base fun v w => if v == w then some v else none).1

end Facts

abbrev Relations := Facts Var (List (Var × Int))

structure Tail where
  links : List (Var × Var × Int × Option Int) := []
  next : Lean.PersistentHashMap Var (Var × Int) := {}
  depth : Lean.PersistentHashMap Var Nat := {}
  used : Lean.PersistentHashMap Var Unit := {}
  upper : Lean.PersistentHashMap Var Int := {}

def Tail.isParent (t : Tail) (x : Var) : Bool := !t.links.isEmpty && t.used.contains x

def Tail.hasParent (t : Tail) (x : Var) : Bool := !t.links.isEmpty && t.next.contains x

def Tail.limit (t : Tail) (x : Var) : Option Int := if t.links.isEmpty then none else t.upper.find? x

def Tail.same (a b : Tail) : Bool :=
  withPtrEq a.links b.links (fun _ => a.links == b.links) (by intro h; simp [h])

def Tail.insert (t : Tail) (x y : Var) (d : Int) (mv m : Option Int) : Tail :=
  { links := (x, y, d, mv) :: t.links
    next := t.next.insert x (y, d)
    depth := t.depth.insert x (t.depth.findD y 0 + 1)
    used := t.used.insert y ()
    upper := match m with | some n => t.upper.insert x (n + d) | none => t.upper }

def Tail.expand (t : Tail) (rel : Relations) : Relations :=
  t.links.foldr (fun (x, y, d, _) m => m.insert x ((y, d) :: (m.getD y []).map fun (z, e) => (z, d + e))) rel

def Tail.common (t : Tail) (a b : Var × Int) : Option (Var × Int) := Id.run do
  let mut (x, dx) := a
  let mut (y, dy) := b
  for _ in [0:t.depth.findD x 0 + t.depth.findD y 0 + 1] do
    if x == y then return some (x, max dx dy)
    if t.depth.findD x 0 ≥ t.depth.findD y 0 then
      let some (z, d) := t.next.find? x | return none
      x := z
      dx := dx + d
    else
      let some (z, d) := t.next.find? y | return none
      y := z
      dy := dy + d
  return none

private def Tail.row (t : Tail) (x : Var) : List (Var × Int) := Id.run do
  let mut x := x
  let mut d : Int := 0
  let mut row := []
  for _ in [:t.depth.findD x 0] do
    let some (y, e) := t.next.find? x | break
    d := d + e
    row := (y, d) :: row
    x := y
  return row.reverse

private def upperPaths (rel : Relations) (tails : Tail) (seed : List (Var × Int)) : List (Var × Int) := Id.run do
  if seed.all fun (y, _) => (rel.getD y []).isEmpty && !tails.hasParent y then return seed
  let mut best : Std.HashMap Var Int := seed.foldl (fun m (y, d) => m.insert y (match m[y]? with | some e => min e d | none => d)) {}
  let mut added : Std.HashMap Var Nat := {}
  let mut log : List (Nat × Var × Int) := []
  let mut n := 0
  let mut front := seed
  for _ in [0:3] do
    let mut next := []
    for (y, d) in front do
      let closed := tails.hasParent y
      for (z, e) in (if closed then tails.row y else rel.getD y []) do
        if !best[z]?.any (· ≤ d + e) then
          best := best.insert z (d + e)
          added := added.insert z n
          log := (n, z, d + e) :: log
          n := n + 1
          unless closed do next := (z, d + e) :: next
    front := next
  return log.filterMap (fun (n, z, d) => if added[z]? == some n then some (z, d) else none) ++ seed.filter (!added.contains ·.1)

def ubsIn (rel : Relations) (seed : List (Var × Int)) : List (Var × Int) := upperPaths rel {} seed

def clOf (rel : Relations) : Std.HashMap Var (Thunk (List (Var × Int))) :=
  rel.fold (init := {}) fun m x _ => m.insert x (Thunk.mk fun _ => ubsIn rel [(x, 0)])

structure CmpUses where
  peers : Std.HashMap Var (Option (List Var)) := {}
  repeated : Std.HashSet Var := {}

structure Ctx where
  bits : Nat
  cmpUses : Thunk CmpUses := Thunk.pure {}
  sums : Std.HashMap Lean.Name Sum := {}
  natPos : Std.HashMap Lean.Name (List Nat) := {}
  shapes : Facts Var Sum := {}
  maxv : Facts Var Nat := {}
  minv : Facts Var Nat := {}
  rel : Relations := {}
  into : Facts Var (List Var) := {}
  cl : Std.HashMap Var (Thunk (List (Var × Int))) := {}
  tails : Tail := {}
  levels : Array (Lean.PersistentHashMap Var Int) := #[]
  ctors : Facts Var (List (Nat × Var)) := {}
  frel : Facts (Var × Nat) (List (Var × Int)) := {}
  fprojs : Facts (Var × Nat) Var := {}
  vals : Facts Var Nat := {}
  cmps : Facts Var (ArithOp × Var × Var) := {}
  clones : Std.HashMap Lean.Name (Lean.Name × List (Nat × Nat) × List Entry) := {}
  subs : Facts Var (Var × Var) := {}
  cols : Facts Var (List Nat) := {}
  colEnts : List Entry := []
  sarrs : Std.HashMap Var (List Nat) := {}
  elems : Lean.PersistentHashMap Var (List Nat) := {}
  natUsed : List Var := []
  gloads : List (Var × Nat) := []
  deopt : Option (Lean.Name × List Var × Place.TL) := none
  objPs : List Var := []
  dirty : Bool := false
  quiet : Lean.Name → Bool := fun _ => false
  atEnds : Facts Var Var := {}
  wide : Facts Var (Var × Lean.Name × Operand × Operand) := {}
  w128 : Facts Var Var := {}
  tag : Bool := true

def meetRel (a b : List (Var × Int)) : List (Var × Int) :=
  if withPtrEq a b (fun _ => a == b) (by intro h; subst h; simp) then a else
  if a.length * b.length ≤ 256 then a.filterMap fun (y, d) => (b.find? (·.1 == y)).map fun (_, e) => (y, max d e) else
  let m : Std.HashMap Var Int := b.foldr (fun (y, e) m => m.insert y e) {}
  a.filterMap fun (y, d) => m[y]?.map fun e => (y, max d e)

def relInsert (l : List (Var × Int)) (y : Var) (d : Int) : List (Var × Int) :=
  if l.any (fun (z, e) => z == y && e ≤ d) then l else (y, d) :: l.filter (·.1 != y)

def intoOf (rel : Relations) : Facts Var (List Var) :=
  rel.fold (init := {}) fun m x l => l.foldl (fun m (y, _) => m.insert y (x :: m.getD y [])) m

private def smaller (a b : Option Int) : Option Int :=
  match a, b with
  | some i, some j => some (min i j)
  | none, b => b
  | a, none => a

def Ctx.direct (c : Ctx) (x : Var) : Option Int := c.maxv[x]?.map Int.ofNat

private def Ctx.propagate (c : Ctx) (rows : List Var) (maxima : List Var := []) (tighter := false) : Ctx := Id.run do
  if c.rel.isEmpty && c.tails.links.isEmpty then return { c with levels := #[] }
  let rows := if c.levels.isEmpty then c.tails.next.foldl (fun l x _ => x :: l) c.rel.keys else rows
  if rows.isEmpty && maxima.isEmpty then return c
  let mut levels := if c.levels.isEmpty then #[{}, {}, {}] else c.levels
  let mut more := maxima
  for i in [0:3] do
    let mut layer := levels[i]!
    let prev := if i == 0 then none else some levels[i-1]!
    let mut todo := rows
    let mut pending : Std.HashMap Var (Option Int) := {}
    let bound (y : Var) := (prev.bind fun l => l.find? y) <|> c.direct y
    for y in more do
      for x in c.into.getD y [] do
        if pending.contains x then
          if tighter then pending := pending.insert x none
        else
          let update := if tighter && !rows.contains x then
              (c.rel.getD x []).lookup y |>.bind fun d => (bound y).map (· + d)
            else none
          pending := pending.insert x update
          todo := x :: todo
    more := maxima
    for x in todo do
      let base := c.direct x
      let m := match pending.getD x none with
        | some n => smaller (layer.find? x) (some n)
        | none => (c.rel.getD x []).foldl (init := c.tails.limit x) fun m (y, d) =>
          smaller m ((bound y).map (· + d))
      let m := m.filter fun n => base.all (n < ·)
      if layer.find? x != m then
        layer := match m with | some n => layer.insert x n | none => layer.erase x
        if !tighter || !maxima.contains x then more := x :: more
    levels := levels.set! i layer
  return { c with levels }

def Ctx.start (c : Ctx) : Ctx :=
  if c.levels.isEmpty && c.rel.fold (init := false) (fun r _ l => r || l matches _ :: _ :: _) then c.propagate [] else c

def Ctx.expand (c : Ctx) : Ctx :=
  if c.tails.links.isEmpty then c else
  let rel := c.tails.expand c.rel
  Ctx.start { c with tails := {}, rel, into := intoOf rel, cl := clOf rel }

def Ctx.setMax (c : Ctx) (x : Var) (m : Nat) : Ctx :=
  let old := c.maxv[x]?
  if old == some m then c else
  let c := if c.tails.isParent x then c.expand else c
  let c := { c with maxv := c.maxv.insert x m }
  if c.levels.isEmpty then c else
  let rows := if c.rel.contains x || (c.tails.limit x).isSome then [x] else []
  let maxima := if c.into.contains x then [x] else []
  if rows.isEmpty && maxima.isEmpty then c else c.propagate rows maxima (old.all (m < ·))

private def Ctx.meetSince (base a b : Ctx) : Ctx :=
  let (a, b) := if a.tails.same b.tails then (a, b) else (a.expand, b.expand)
  let keep {α} : List α → Option (List α) := fun l => if l.isEmpty then none else some l
  let bounds := fun l r => keep (meetRel l r)
  let (maxv, maxima) := a.maxv.meetSince b.maxv base.maxv fun v w => some (max v w)
  let (rel, rows) := a.rel.meetSince b.rel base.rel bounds
  let m := { a with
      dirty := a.dirty || b.dirty
      shapes := a.shapes.agreeSince b.shapes base.shapes
      maxv, rel
      minv := (a.minv.meetSince b.minv base.minv fun v w => some (min v w)).1
      ctors := a.ctors.agreeSince b.ctors base.ctors
      frel := (a.frel.meetSince b.frel base.frel bounds).1
      fprojs := a.fprojs.agreeSince b.fprojs base.fprojs
      vals := a.vals.agreeSince b.vals base.vals
      cmps := a.cmps.agreeSince b.cmps base.cmps
      atEnds := a.atEnds.agreeSince b.atEnds base.atEnds
      wide := (a.wide.meetSince b.wide base.wide fun v@(s, g, p, q) (s', g', p', q') =>
        if s' == s && g' == g && p'.var == p.var && q'.var == q.var then some v else none).1
      w128 := a.w128.agreeSince b.w128 base.w128
      subs := a.subs.agreeSince b.subs base.subs
      cols := (a.cols.meetSince b.cols base.cols fun v w => keep (v.filter w.contains)).1
      cl := if rows.isEmpty then a.cl else {} }
  if m.levels.isEmpty then m else m.propagate (rows ++ maxima) maxima

def Ctx.meet (a b : Ctx) : Ctx := meetSince { bits := a.bits } a b

inductive Outcome where
  | narrowed | kept | folded | summary | cloned | guarded | dropped
  deriving BEq, Inhabited

def Outcome.name : Outcome → String
  | .narrowed => "narrowed" | .kept => "kept" | .folded => "folded" | .summary => "summary" | .cloned => "cloned"
  | .guarded => "guarded" | .dropped => "dropped"

structure Tally where
  kept : Nat := 0
  weakCmp : Nat := 0
  folded : Nat := 0
  summaries : Nat := 0
  deriving Inhabited

def Tally.add (t : Tally) (o : Outcome) (weak : Bool) : Tally := match o with
  | .kept => { t with kept := t.kept + 1 }
  | .folded => { t with folded := t.folded + 1 }
  | .summary => { t with summaries := t.summaries + 1 }
  | .narrowed => if weak then { t with weakCmp := t.weakCmp + 1 } else t
  | .cloned | .guarded | .dropped => t

structure St where
  next : Nat
  log : Array String := #[]
  tally : Tally := {}
  jumps : Std.HashMap JoinId (List (Ctx × List Var)) := {}
  selfCtxs : List (Ctx × List Var) := []
  rets : Array Sum := #[]
  selfCalls : Array (List (Option Nat)) := #[]
  unproved : List (Var × List Entry) := []
  calls : Array (Lean.Name × List (Option Nat)) := #[]
  wideNats : Std.HashSet Var := {}
  wideOps : Std.HashMap Var String := {}

abbrev M := StateM St

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

def record (decl : Lean.Name) (place op : String) (o : Outcome) (why : String) (weak := false) : M Unit :=
  modify fun s => { s with log := s.log.push s!"narrow\t{decl}\t{place}\t{if op.isEmpty then "" else op ++ "\t"}{o.name}\t{why}",
                           tally := s.tally.add o weak }

def note (decl : Lean.Name) (x : Var) (op : String) (o : Outcome) (why : String) (weak := false) : M Unit :=
  record decl s!"x_{x}" op o why weak

def Ctx.ubs (c : Ctx) (seed : List (Var × Int)) : List (Var × Int) :=
  match seed with
  | [(x, 0)] => match c.cl[x]? with
    | some u => u.get
    | none => ubsIn c.rel seed
  | _ => ubsIn c.rel seed

def Ctx.relative (c : Ctx) (seed : List (Var × Int)) : List (Var × Int) :=
  if c.tails.links.isEmpty then c.ubs seed else upperPaths c.rel c.tails seed

private def Ctx.pathBound (c : Ctx) (x : Var) : Nat → Option Int
  | 0 => c.direct x
  | n+1 =>
    let m := smaller (c.direct x) (c.tails.limit x)
    (c.rel.getD x []).foldl (fun m (y, d) => smaller m ((c.pathBound y n).map (· + d))) m

def Ctx.bound (c : Ctx) (x : Var) : Option Nat :=
  if !c.levels.isEmpty then (c.levels[2]!.find? x).map Int.toNat <|> c.maxv[x]?
  else if c.rel.isEmpty && c.tails.links.isEmpty then c.maxv[x]?
  else (c.pathBound x 3).map Int.toNat

private def Ctx.relChanged (c : Ctx) (x : Var) (dominated := false) (tighter := false) : Ctx :=
  let c := { c with cl := {} }
  if c.levels.isEmpty then
    if c.rel.getD x [] matches _ :: _ :: _ then c.propagate [] else c
  else if dominated then c else c.propagate [x] [] tighter

private def edgePresent (x y : Var) : List (Var × Int) → List Var → Bool
  | [], _ | _, [] => false
  | (z, _) :: zs, w :: ws =>
    z == y || (if w == x then zs.any (·.1 == y) else edgePresent x y zs ws)

def Ctx.addRel (c : Ctx) (x y : Var) (d : Int) : Ctx :=
  let c := if c.tails.isParent x || c.tails.hasParent x then c.expand else c
  let old := c.rel.getD x []
  let sources := c.into.getD y []
  let present := edgePresent x y old sources
  if present && old.any (fun (z, e) => z == y && e ≤ d) then c else
  let row := (y, d) :: (if present then old.filter (·.1 != y) else old)
  let dominated := !c.levels.isEmpty && ((c.levels[1]!.find? y) <|> c.direct y).all fun n =>
    (c.direct x).any (· ≤ n + d)
  Ctx.relChanged { c with rel := c.rel.insert x row, into := if present then c.into else c.into.insert y (x :: sources) } x dominated true

def Ctx.putRel (c : Ctx) (x : Var) (l : List (Var × Int)) : Ctx :=
  let c := if c.tails.isParent x || c.tails.hasParent x then c.expand else c
  Ctx.relChanged { c with rel := c.rel.insert x l, into := l.foldl (fun m (y, _) => m.insert y (x :: m.getD y [])) c.into } x

def Ctx.addFacts (c : Ctx) (z a b : Var) : Ctx :=
  let c := match c.minv[b]? with | some m => c.addRel a z (-(Int.ofNat m)) | none => c
  let c := match c.minv[a]? with | some m => c.addRel b z (-(Int.ofNat m)) | none => c
  let c := match c.maxv[b]? with | some m => c.addRel z a (Int.ofNat m) | none => c
  match c.maxv[a]? with | some m => c.addRel z b (Int.ofNat m) | none => c

def Ctx.lower (c : Ctx) (x : Var) : Nat := c.minv[x]?.getD 0

def Ctx.small (c : Ctx) (x : Var) : Bool := c.tag && (c.bound x).any (· ≤ smallMaxOn c.bits)

def Ctx.setSmall (c : Ctx) (x : Var) : Ctx := if c.tag then c.setMax x (smallMaxOn c.bits) else c

def Ctx.decide? (c : Ctx) (op : ArithOp) (a b : Var) : Option Bool :=
  let (la, lb) := (c.lower a, c.lower b)
  match op with
  | .lt => if (c.bound a).any (· < lb) then some true else if (c.bound b).any (· ≤ la) then some false else none
  | .le => if (c.bound a).any (· ≤ lb) then some true else if (c.bound b).any (· < la) then some false else none
  | .eq =>
    let (ba, bb) := (Thunk.mk fun _ => c.bound a, Thunk.mk fun _ => c.bound b)
    if ba.get.any (· < lb) || bb.get.any (· < la) then some false
    else if ba.get == some la && bb.get == some lb && la == lb then some true else none
  | _ => none

def Ctx.tighten (c : Ctx) (x : Var) (m : Nat) : Ctx :=
  c.setMax x (match c.bound x with | some o => min o m | none => m)

def Ctx.learn (c : Ctx) (x : Var) (tag : Nat) : Ctx :=
  let c := { c with vals := c.vals.insert x tag }
  let c := match tag, c.atEnds[x]? with
    | 0, some i => c.tighten i (smallMaxOn c.bits - 1)
    | _, _ => c
  let c := match tag, c.cmps[x]? with
    | 1, some (ArithOp.lt, a, b) => c.addRel a b (-1)
    | 0, some (ArithOp.lt, a, b) => match c.subs[a]?, c.minv[b]? with
      | some (s, t), some m => if m ≥ 1 then c.addRel t s (-(Int.ofNat m)) else c
      | _, _ => c
    | 1, some (ArithOp.le, a, b) => c.addRel a b 0
    | 1, some (ArithOp.eq, a, b) => (c.addRel a b 0).addRel b a 0
    | 0, some (ArithOp.eq, a, b) =>
      let le (x y : Var) := (c.relative [(x, 0)]).any fun (w, d) => w == y && d ≤ 0
      let c := if le a b then c.addRel a b (-1) else c
      if le b a then c.addRel b a (-1) else c
    | _, _ => c
  match tag, c.cmps[x]? with
  | 1, some (ArithOp.lt, a, b) => match c.bound b with
    | some mb => if mb == 0 then c else c.tighten a (mb - 1)
    | none => c
  | 1, some (ArithOp.le, a, b) => match c.bound b with | some mb => c.tighten a mb | none => c
  | 1, some (ArithOp.eq, a, b) =>
    let c := match c.bound b with | some mb => c.tighten a mb | none => c
    match c.bound a with | some ma => c.tighten b ma | none => c
  | 0, some (ArithOp.lt, a, b) => match c.bound a with | some ma => c.tighten b ma | none => c
  | 0, some (ArithOp.le, a, b) => match c.bound a with
    | some ma => if ma == 0 then c else c.tighten b (ma - 1)
    | none => c
  | _, _ => c

def introduced : List Lean.Name := Bounds.introduced

def nextFacts (c : Ctx) (x i : Var) (inStr : Bool) : Ctx :=
  let c := { (c.addRel x i 4).addRel i x (-1) with minv := c.minv.insert x (c.lower i + 1) }
  if inStr then c.setSmall x else
  match c.bound i with
  | some m => if m + 4 ≤ smallMaxOn c.bits then c.setMax x (m + 4) else c
  | none => c

def allCols : List Nat := List.range 8

def colWrites : List (Lean.Name × Nat × Option Nat) :=
  Prim.table (· matches .arr .arr .push | .arr .arr .set! | .arr .arr .set | .arr .arr .uset | .arr .arr .pop | .arr .arr .swap | .arr .arr .swapIfInBounds | .setIfInBounds .arr)
    fun r => (r.arg? .arr).map (r.name, ·, r.arg? .val)

def colReads : List (Lean.Name × Nat × Option Nat) :=
  Prim.table (· matches .arr .arr .get! | .arr .arr .get | .arr .arr .uget) fun r => (r.arg? .arr).map (r.name, ·, r.arg? .dflt)

def Ctx.smalls (c : Ctx) (v : Var) : List Nat :=
  match c.shapes[v]? with | some s@(.ctor ..) => allCols.filter s.field | _ => []

def Ctx.colStep (c : Ctx) (x : Var) (f : Lean.Name) (xs : List Var) : Ctx :=
  let cols (i : Nat) : List Nat := (xs[i]?.bind (c.cols[·]?)).getD []
  let set (ks : List Nat) : Ctx := if ks.isEmpty then c else { c with cols := c.cols.insert x ks }
  let op := Prim.op? f
  if op == some (.arr .arr .mkEmpty) then set allCols
  else if op == some (.arr .arr .replicate) then set (((Prim.arg? f .val).bind (xs[·]?) |>.map c.smalls).getD [])
  else if op == some (.arr .arr .append) then
    let atRole (r : Prim.Role) := ((Prim.arg? f r).map cols).getD []
    set ((atRole .arr).filter (atRole .arr2).contains)
  else if let some (a, v?) := colWrites.lookup f then
    set (match v? with | some v => (cols a).filter ((xs[v]?.map c.smalls).getD []).contains | none => cols a)
  else if let some (a, d?) := colReads.lookup f then
    let ks := match d? with | some d => (cols a).filter ((xs[d]?.map c.smalls).getD []).contains | none => cols a
    let c := match xs[a]?.bind (c.sarrs[·]?) with | some fs => { c with elems := c.elems.insert x fs } | none => c
    if ks.isEmpty then c else { c with shapes := c.shapes.insert x (.ctor (allCols.map ks.contains)) }
  else c

def natArith? (f : Lean.Name) : Option ArithOp :=
  match Prim.numOp? .nat f with
  | some .add => some .add | some .mul => some .mul | some .sub => some .sub
  | some .div => some .div | some .mod => some .mod | some .shr => some .shr
  | some .shl | some .pow | some .decEq | some .decLt | some .decLe | some .land | some .lor | some .xor | none => none

def natCmp? (f : Lean.Name) : Option ArithOp :=
  match Prim.numOp? .nat f with
  | some .decLt => some .lt | some .decLe => some .le | some .decEq => some .eq
  | some .add | some .sub | some .mul | some .div | some .mod | some .shl | some .shr | some .pow | some .land | some .lor | some .xor | none => none


def Ctx.fieldUbs (c : Ctx) (v : Var) : List (Nat × List (Var × Int)) :=
  match c.ctors[v]? with
  | some fs => fs.map fun (k, f) => (k, c.relative [(f, 0)])
  | none => c.frel.fold (init := []) fun l (s, k) r => if s == v then (k, c.relative r) :: l else l

def Ctx.fieldUbsAt (c : Ctx) (v : Var) (k : Nat) : Option (List (Var × Int)) :=
  match c.ctors[v]? with
  | some fs => (fs.find? (·.1 == k)).map fun (_, f) => c.relative [(f, 0)]
  | none => c.frel[(v, k)]?.map c.relative

def elemCol : Nat := 8

def Entry.holds (c : Ctx) (xs : List Var) : Entry → Bool
  | .rel p k j => match xs[p]?, xs[j]? with
    | some a, some b => (c.fieldUbsAt a k).any fun l => l.any fun (y, d) => y == b && d ≤ 0
    | _, _ => false
  | .lower p m => (xs[p]?.bind (c.minv[·]?)).any (· ≥ m)
  | .le p j => match xs[p]?, xs[j]? with
    | some a, some b => (c.relative [(a, 0)]).any fun (y, d) => y == b && d ≤ 0
    | _, _ => false
  | .col p k => (xs[p]?.bind (c.cols[·]?)).any (·.contains k)
  | .gseed p b => (xs[p]?.bind c.bound).any (· ≤ b)
  | .gload .. => true

private def CmpUses.add (u : CmpUses) (active : Lean.PersistentHashMap Var Unit) (x : Var) (peer : Option Var) : CmpUses :=
  if !active.contains x then u else
  match u.peers[x]? with
  | some (some ys) => { u with peers := u.peers.insert x (peer.map (· :: ys)) }
  | _ => u

def CmpUses.collect (c : Code) (single : Option Var := none) : CmpUses :=
  let visit : Code.Visit (StateM CmpUses) (Lean.PersistentHashMap Var Unit) := {
    scope := { letK := fun active x _ _ => if single.isSome then active else active.insert x () }
    pre := fun active node => do
      let use (u : CmpUses) (x : Var) := u.add active x none
      modify fun u => match node with
        | .let x _ _ e _ =>
          let u := match e with
            | .prim g [a, b] =>
              if a.var != b.var && (natCmp? g).isSome then
                (u.add active a.var (some b.var)).add active b.var (some a.var)
              else use (use u a.var) b.var
            | _ => e.vars.foldl use u
          if single.isSome then u else if u.peers.contains x then { u with repeated := u.repeated.insert x }
          else { u with peers := u.peers.insert x (some []) }
        | .jmp _ xs => xs.foldl (fun u x => use u x.var) u
        | .cases x .. | .ret x => use u x.var
        | .inc x .. | .dec x .. => use u x
        | .jp .. | .unreachable => u
      return true }
  let (active, init) := match single with
    | some x => (({} : Lean.PersistentHashMap Var Unit).insert x (), { peers := {(x, some [])} : CmpUses })
    | none => ({}, {})
  (Code.visitM visit active c).run init |>.2

def cmpOnly (x : Var) (c : Code) : Option (List Var) :=
  ((CmpUses.collect c (some x)).peers.getD x none).map List.reverse

def CmpUses.atLet (u : CmpUses) (x : Var) (k : Code) : Option (List Var) :=
  match u.peers[x]? with
  | some xs => if u.repeated.contains x then cmpOnly x k else xs.map List.reverse
  | none => cmpOnly x k

def wrap (ops : List (Var × Place.TL × Expr)) (k : Code) : Code := ops.foldr (fun (x, t, e) k => .let x t false e k) k

def wideOf : ArithOp → Option WideOp
  | .add => some .add | .mul => some .mul | .sub => some .sub | .div => some .div | .mod => some .mod | .shr => some .shr
  | .lt => some .lt | .le => some .le | .eq => some .eq
  | .subx => none

def Ctx.word128 (c : Ctx) (a : Operand) : M (Option (List (Var × Place.TL × Expr) × Operand)) := do
  if let some w := c.w128[a.var]? then return some ([], { a with var := w })
  if let (some n, some m) := (c.bound a, c.minv[a.var]?) then
    if n == m && n < 2 ^ 128 then
      let w ← fresh
      return some ([(w, .u128, .wide (.const n) [])], Operand.of w)
  if c.small a then
    let (s, w) := (← fresh, ← fresh)
    modify fun st => { st with wideNats := st.wideNats.insert s }
    return some ([(s, .natWord .u64, .natSmall .u64 a), (w, .u128, .wide .ofWord [Operand.of s])], Operand.of w)
  return none

def Ctx.wideOp? (c : Ctx) (op : WideOp) (a b : Operand) (m : Nat) (ty : Place.TL := .u128) : M (Option (List (Var × Place.TL × Expr) × Var)) := do
  if 2 ^ 128 ≤ m then return none
  if (op matches .div | .mod) && !(c.bound b).any (· < 2 ^ 64) then return none
  let some (pa, wa) ← c.word128 a | return none
  let some (pb, wb) ← c.word128 b | return none
  let w ← fresh
  return some (pa ++ pb ++ [(w, ty, .wide op [wa, wb])], w)

def Ctx.addWide (c : Ctx) (x w : Var) (m : Nat) : M Ctx := do
  modify fun s => { s with wideNats := s.wideNats.insert x }
  return { c.setMax x m with w128 := c.w128.insert x w }

def assumeSmall (c c' : Ctx) (vs : List Var) (k : Code) : M Code := do
  let mut k := k
  for v in (dedup vs).filter (fun v => c'.small v && !c.small v && !c'.w128.contains v) do
    k := .let (← fresh) (.natWord .usize) false (.natSmall .usize (Operand.of v)) k
  return k

def projects (x : Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ (.proj _ y) _ => y.var == x
  | _ => false

def Ctx.replays (c : Ctx) : Expr → Bool
  | .call g _ | .prim g _ => c.quiet g
  | .ap .. | .op (.clo (.call _)) _ | .op (.late _) _ | .op (.fuse _) _ | .op (.lb _) _ | .op (.drop _) _ | .op (.cat _) _ | .op (.excl _) _ => false
  | .op (.arr op _) _ => op.replayableRead
  | .op (.clo (.test ..)) _ | .op (.clo (.get _)) _ | .op (.clo .keep) _
  | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => true

def Ctx.loadReplays (c : Ctx) (e : Expr) (b : Nat) : Bool := match e with
  | .prim f ys => match colReads.lookup f with
    | some (_, some i) => ((ys[i]?).bind (c.bound ·.var)).any (· ≤ b)
    | some (_, none) => true
    | none => c.replays e
  | _ => c.replays e

def Ctx.gload? (c : Ctx) (x : Var) (e : Expr) : Option (Nat × Lean.Name × List Var × Place.TL) :=
  if c.small x || c.dirty then none else do
    let b ← c.gloads.lookup x
    guard (c.loadReplays e b)
    let (slow, ps, rt) ← c.deopt
    return (b, slow, ps, rt)

def loadGuard (x : Var) (ty : Place.TL) (ct : Bool) (e : Expr) (b : Nat) (slow : Lean.Name) (ps : List Var) (rt : Place.TL) (k : Code) : M Code := do
  let (bu, bv, t, r) := (← fresh, ← fresh, ← fresh, ← fresh)
  return .let x ty ct e (wrap [(bu, .usize, .lit (.int .usize b)), (bv, Place.TL.nat, .natBox (Operand.of bu)), (t, .bool, .natCmp .le (Operand.of x) (Operand.of bv) true)]
    (.cases (Operand.of t) [(0, .let r rt false (.call slow (ps.map Operand.of)) (.ret (Operand.of r))), (1, k)] none))

structure LetCx where
  decl : Lean.Name
  c : Ctx
  x : Var
  ty : Place.TL
  ct : Bool
  e : Expr
  k : Code
  next : Ctx → M Code

def LetCx.emit (cx : LetCx) (c : Ctx) : M Code := return .let cx.x cx.ty cx.ct cx.e (← cx.next c)

private def letCtx (c : Ctx) (x : Var) (e : Expr) : Ctx :=
  let c := match e with | .prim f xs => c.colStep x f (xs.map (·.var)) | _ => c
  let c := if c.dirty || c.objPs.isEmpty then c else
    let used : List Var := match e with
      | .prim f xs => if (Prim.op? f).any PrimOp.readsArray then [] else xs.map (·.var)
      | .call _ xs | .pap _ _ _ xs => xs.map (·.var) | .ctor _ _ _ _ fs => fs.map (·.2.var) | .ap f xs => f.var :: xs.map (·.var) | .lit .. | .var .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => []
      | .op _ xs => xs.map (·.var)
    if used.any c.objPs.contains then { c with dirty := true } else c
  c

private def convSt (cx : LetCx) (g : Lean.Name) (a : Operand) : M (Option Code) := do
  let ⟨decl, c, x, ty, ct, e, _, next⟩ := cx
  match Prim.convOp? g with
  | some (.u64, .nat) | some (.usize, .nat) =>
    let w ← fresh
    let top := if Prim.convOp? g == some (.usize, .nat) then Ty.usize.maxOn c.bits else 2 ^ 64 - 1
    return some (.let x ty ct e (.let w (.u128) false (.wide .ofWord [a]) (← next (← c.addWide x w top))))
  | some (.nat, .u64) =>
    if c.small a then
      note decl x (toString g) .narrowed s!"max={(c.bound a).getD 0}"
      let s ← fresh
      return some (.let s (.natWord .u64) false (.natSmall .u64 a) (.let x ty ct (.var (Operand.of s)) (← next c)))
    if let some w := c.w128[a.var]? then
      note decl x (toString g) .narrowed s!"max={(c.bound a).getD 0}: the low word of a 128-bit word"
      return some (.let x ty ct (.wide (.toWord .u64) [{ a with var := w }]) (← next c))
    note decl x (toString g) .kept "operand without a proven bound"
    return some (.let x ty ct e (← next c))
  | some (.nat, .u8) | some (.nat, .u16) | some (.nat, .u32) | some (.nat, .usize)
  | some (.nat, .i8) | some (.nat, .i16) | some (.nat, .i32) | some (.nat, .i64) =>
    if c.small a && (ty.lay matches .u8 | .u16 | .u32 | .u64 | .usize) then
      note decl x "ofNat" .narrowed s!"max={(c.bound a).getD 0}"
      let s ← fresh
      return some (.let s (.natWord ty.lay) false (.natSmall ty.lay a) (.let x ty ct (.var (Operand.of s)) (← next c)))
    if let (some w, true) := (c.w128[a.var]?, ty.lay matches .u8 | .u16 | .u32 | .u64 | .usize) then
      note decl x "ofNat" .narrowed s!"max={(c.bound a).getD 0}: the low bits of a 128-bit word"
      return some (.let x ty ct (.wide (.toWord ty.lay) [{ a with var := w }]) (← next c))
    note decl x "ofNat" .kept "operand without a proven bound"
    return some (.let x ty ct e (← next c))
  | some (.nat, .f32) =>
    if (c.bound a).any (· ≤ 2 ^ 24) then
      note decl x (toString g) .narrowed s!"max={(c.bound a).getD 0}"
      let s ← fresh
      return some (.let s (.natWord .f32) false (.natSmall .f32 a) (.let x ty ct (.var (Operand.of s)) (← next c)))
    note decl x (toString g) .kept "operand not proven below 2^24"
    return some (.let x ty ct e (← next c))
  | _ => pure none

private def varSt (cx : LetCx) (y : Operand) : M Code := do
  let ⟨_, c, x, ty, ct, e, _, next⟩ := cx
  let c := match c.bound y with | some m => c.setMax x m | none => c
  let c := match c.minv[y.var]? with | some m => { c with minv := c.minv.insert x m } | none => c
  let c := match c.vals[y.var]? with | some t => { c with vals := c.vals.insert x t } | none => c
  let c := match c.shapes[y.var]? with | some t => { c with shapes := c.shapes.insert x t } | none => c
  let c := match c.cols[y.var]? with | some t => { c with cols := c.cols.insert x t } | none => c
  return .let x ty ct e (← next ((c.addRel x y 0).addRel y x 0))

private def binFacts (c : Ctx) (x : Var) (f : Lean.Name) (a b : Operand) : Ctx :=
  let o := Prim.numOp? .nat f
  let c := if o == some .add then c.addFacts x a b else c
  let c := if o == some .sub then
      let c := { c with subs := c.subs.insert x (a.var, b.var) }
      match c.bound b with | some m => c.addRel a x (Int.ofNat m) | none => c
    else c
  let c := if o == some .mul then
      let c := if c.lower a ≥ 1 then c.addRel b x 0 else c
      if c.lower b ≥ 1 then c.addRel a x 0 else c
    else c
  c

private def arithSt (cx : LetCx) (f : Lean.Name) (op : ArithOp) (a b : Operand) : M Code := do
  let ⟨decl, c, x, ty, ct, e, k, next⟩ := cx
  let r? := match c.bound a, c.bound b with
    | some ma, some mb =>
      some (if op == ArithOp.add then ma + mb else if op == ArithOp.mul then ma * mb else ma)
    | _, _ => none
  match r? with
  | some m =>
    if c.small a && c.small b && m ≤ smallMaxOn c.bits then
      let mb' := (c.bound b).getD 0
      let (sa, sb, s) := (← fresh, ← fresh, ← fresh)
      let exact := op == ArithOp.sub && (c.lower a ≥ mb' || (c.relative [(b, 0)]).any fun (y, d) => y == a.var && d ≤ 0)
      note decl x (toString f) .narrowed s!"max={m}{if exact then " exact" else ""}"
      let c' := c.setMax x m
      let c' := if op == ArithOp.add then { c' with minv := c'.minv.insert x (c.lower a + c.lower b) } else c'
      return wrap [(sa, .natWord .usize, .natSmall .usize a), (sb, .natWord .usize, .natSmall .usize b),
          (s, .usize, .arith (if exact then ArithOp.subx else op) (Operand.of sa) (Operand.of sb))]
        (.let x ty ct (.natBox (Operand.of s)) (← next c'))
    if op == ArithOp.add && c.small a && c.small b && m < 2 ^ c.bits && (c.cmpUses.get.atLet x k).any (·.all c.small) then
      let (sa, sb, s) := (← fresh, ← fresh, ← fresh)
      note decl x (toString f) .narrowed s!"max={m}: a word below 2^{c.bits}, only compared"
      return wrap [(sa, .natWord .usize, .natSmall .usize a), (sb, .natWord .usize, .natSmall .usize b), (s, .usize, .arith op (Operand.of sa) (Operand.of sb))]
        (← next { c.setMax x m with wide := c.wide.insert x (s, f, a, b) })
    if let some wop := wideOf op then
      if let some (ls, w) ← c.wideOp? wop a b m then
        note decl x (toString f) .narrowed s!"max={m}: a 128-bit word"
        modify fun s => { s with wideOps := s.wideOps.insert x (toString f) }
        return wrap ls (.let x ty ct e (← next (← c.addWide x w m)))
    note decl x (toString f) .kept s!"result may exceed 2^{c.bits - 1}-1 (max={m})"
    return .let x ty ct e (← next c)
  | none =>
    let c' := if op != ArithOp.add && op != ArithOp.mul then (match c.bound a with | some ma => c.tighten x ma | none => c) else c
    note decl x (toString f) .kept "operand without a proven bound"
    return .let x ty ct e (← next c')

private def shlSt (cx : LetCx) (f : Lean.Name) (a b : Operand) : M Code := do
  let ⟨decl, c, x, ty, ct, e, _, next⟩ := cx
  let m? := match c.bound a, c.bound b with
    | some ma, some mb => if ma == 0 then some 0 else if mb < 128 then some (ma * 2 ^ mb) else none
    | _, _ => none
  if let some m := m? then
    if let some (ls, w) ← c.wideOp? .shl a b m then
      note decl x (toString f) .narrowed s!"max={m}: a 128-bit word"
      return wrap ls (.let x ty ct e (← next (← c.addWide x w m)))
  return .let x ty ct e (← next c)

private def cmpSt (cx : LetCx) (f : Lean.Name) (op : ArithOp) (a b : Operand) : M Code := do
  let ⟨decl, c, x, ty, ct, e, _, next⟩ := cx
  let c' := { c with cmps := c.cmps.insert x (op, a.var, b.var) }
  if let some v := c.decide? op a b then
    note decl x (toString f) .folded s!"{v} by bounds (left in [{c.lower a}, {(c.bound a).map toString |>.getD "?"}], right in [{c.lower b}, {(c.bound b).map toString |>.getD "?"}])"
    return .let x ty ct (.lit (.bool v)) (← next { c with vals := c.vals.insert x (if v then 1 else 0) })
  if c.wide.contains a.var || c.wide.contains b.var then
    let other := if c.wide.contains a.var then b else a
    if c.small other || c.wide.contains other.var then
      let w (v : Operand) : M (List (Var × Place.TL × Expr) × Operand) := do
        match c.wide[v.var]? with
        | some (s, _, _, _) => return ([], { v with var := s })
        | none => let u ← fresh; return ([(u, .natWord .usize, .natSmall .usize v)], Operand.of u)
      let (pa, wa) ← w a
      let (pb, wb) ← w b
      note decl x (toString f) .narrowed s!"words: a sum below 2^{c.bits} and a scalar"
      return wrap (pa ++ pb) (.let x ty ct (.arith op wa wb) (← next c))
    let re (v : Operand) : M (List (Var × Place.TL × Expr) × Operand) := do
      match c.wide[v.var]? with
      | some (_, g, p, q) => let u ← fresh; return ([(u, Place.TL.nat, .prim g [p, q])], { v with var := u })
      | none => return ([], v)
    let (pa, a') ← re a
    let (pb, b') ← re b
    note decl x (toString f) .kept s!"a sum below 2^{c.bits} against an operand without a proven bound"
    return wrap (pa ++ pb) (.let x ty ct (.prim f [a', b']) (← next c))
  if c.w128.contains a.var || c.w128.contains b.var then
    if let some wop := wideOf op then
      if let some (ls, w) ← c.wideOp? wop a b 0 ty then
        note decl x (toString f) .narrowed "128-bit words"
        return wrap ls (.let x ty ct (.var (Operand.of w)) (← next c'))
  if c.small a && c.small b then
    let (sa, sb) := (← fresh, ← fresh)
    note decl x (toString f) .narrowed "both sides scalar"
    return wrap [(sa, .natWord .usize, .natSmall .usize a), (sb, .natWord .usize, .natSmall .usize b)]
        (.let x ty ct (.arith op (Operand.of sa) (Operand.of sb)) (← next c'))
  else if c.small b || c.small a then
    note decl x (toString f) .narrowed "one side scalar" (weak := op != .eq)
    return .let x ty ct (.natCmp op a b (c.small b)) (← next c')
  else
    note decl x (toString f) .kept "no operand with a proven bound"
    return .let x ty ct e (← next c')

private def binSt (cx : LetCx) (f : Lean.Name) (a b : Operand) : M Code := do
  let cx := { cx with c := binFacts cx.c cx.x f a b }
  if let some op := natArith? f then arithSt cx f op a b
  else if Prim.numOp? .nat f == some .shl then shlSt cx f a b
  else if let some op := natCmp? f then cmpSt cx f op a b
  else if (Prim.sizeFn? f).isSome then cx.emit (cx.c.setSmall cx.x)
  else if Prim.strOp? f == some .atEnd then cx.emit { cx.c with atEnds := cx.c.atEnds.insert cx.x b.var }
  else if Prim.strOp? f == some .next then cx.emit (nextFacts cx.c cx.x b false)
  else cx.emit cx.c

private def callSt (cx : LetCx) (g : Lean.Name) (xs : List Operand) : M Code := do
  let ⟨decl, c, x, ty, ct, e, _, next⟩ := cx
  let vs := xs.map (·.var)
  if g == decl then
    modify fun s => { s with selfCtxs := (c, vs) :: s.selfCtxs }
    let bad := c.colEnts.filter fun en => !en.holds c vs
    unless bad.isEmpty do
      note decl x (toString g) .guarded s!"tested at this self call: {", ".intercalate (bad.filterMap fun | .col p k => some s!"small-words bit of field {k} of parameter {p}" | .gseed p b => some s!"parameter {p} <= {b}" | _ => none)} not proved"
      modify fun s => { s with unproved := (x, bad) :: s.unproved }
  let mut e := e
  if let some (g', seed, ents) := c.clones[g]? then
    if seed.all (fun (i, b) => (vs[i]?.bind c.bound).any (· ≤ b)) && ents.all (fun en => (match en with | .col _ k => k == elemCol | _ => false) || en.holds c vs) then
      note decl x (toString g) .cloned s!"calls {g'}"
      e := .call g' xs
  if g == decl then modify fun s => { s with selfCalls := s.selfCalls.push (vs.map c.bound) }
  if let .call g' _ := e then modify fun s => { s with calls := s.calls.push (g', vs.map c.bound) }
  if let some sm := c.sums[g]? then
    let sm := match sm with
      | .ctor fs _ ns => if ns.all (·.holds c vs) then sm else .ctor (fs.map fun _ => false) [] []
      | .nat ns => if ns.all (·.holds c vs) then sm else .unk
      | _ => sm
    if sm != .unk && (c.natPos[g]?.getD []).all (fun i => (vs[i]?).any c.small) then
      note decl x (toString g) .summary "result is a scalar or has scalar Nat fields"
      let c := match sm with
        | .nat _ => c.setSmall x
        | .top => { c.setSmall x with shapes := c.shapes.insert x sm }
        | _ => { c with shapes := c.shapes.insert x sm }
      return .let x ty ct e (← next c)
  return .let x ty ct e (← next c)

private def ctorSt (cx : LetCx) (size : Nat) (fs : List (Slot × Operand)) : M Code := do
  let ⟨_, c, x, ty, ct, e, _, next⟩ := cx
  let bs := (List.range size).map fun i => fs.any fun (sl, y) => sl == Slot.Of.obj i && c.small y
  let fo := fs.filterMap fun (sl, y) => match sl with | .obj i => some (i, y.var) | _ => none
  let rs := fo.flatMap fun (i, y) =>
    let u := Thunk.mk fun _ => c.relative [(y, 0)]
    fo.filterMap fun (j, z) => if i != j && u.get.any (fun (w, d) => w == z && d ≤ 0) then some (i, j) else none
  return .let x ty ct e (← next { c with shapes := c.shapes.insert x (.ctor bs rs), ctors := c.ctors.insert x fo })

private def projSt (cx : LetCx) (i : Nat) (y : Operand) : M Code := do
  let ⟨decl, c, x, ty, ct, e, _, next⟩ := cx
  let c0 := c
  let c := if (c.shapes[y.var]?).any (·.field i) then c.setSmall x else c
  let c := match (c.ctors[y.var]?).bind (·.lookup i) with
    | some f =>
      let c := match c.maxv[f]? with | some m => c.setMax x m | none => c
      let c := match c.minv[f]? with | some m => { c with minv := c.minv.insert x m } | none => c
      let c := match c.cols[f]? with | some t => { c with cols := c.cols.insert x t } | none => c
      (c.addRel x f 0).addRel f x 0
    | none => (c.frel[(y.var, i)]?.getD []).foldl (fun c (z, d) => c.addRel x z d) c
  let c := match c.shapes[y.var]? with
    | some (.ctor _ rs _) => rs.foldl (init := c) fun (c : Ctx) (a, b) =>
        let c := if a == i then (match c.fprojs[(y.var, b)]? with | some v => c.addRel x v 0 | none => c) else c
        if b == i then (match c.fprojs[(y.var, a)]? with | some v => c.addRel v x 0 | none => c) else c
    | _ => c
  let c := { c with fprojs := c.fprojs.insert (y.var, i) x }
  if (c.elems.find? y.var).any (·.contains i) && c.natUsed.contains x then
    if c.small x then note decl x "proj" .narrowed s!"field {i} of an element of a small-words array"
    else note decl x "proj" .kept s!"field {i} of a strided array element may be a big number"
  if let some (b, slow, ps, rt) := c.gload? x e then
    note decl x "proj" .guarded s!"field {i} tested <= {b} once; a larger one runs {slow}"
    let c' := c.tighten x b
    return ← loadGuard x ty ct e b slow ps rt (← assumeSmall c c' [x] (← next c'))
  return .let x ty ct e (← assumeSmall c0 c [x] (← next c))

private def primSt (cx : LetCx) (f : Lean.Name) : M Code := do
  let ⟨decl, c, x, ty, ct, e, _, next⟩ := cx
  if let (true, some (b, slow, ps, rt)) := ((colReads.lookup f).isSome, c.gload? x e) then
    note decl x (toString f) .guarded s!"element tested <= {b} once; a larger one runs {slow}"
    let c' := c.tighten x b
    return ← loadGuard x ty ct e b slow ps rt (← assumeSmall c c' [x] (← next c'))
  if (Prim.sizeFn? f).isSome then return .let x ty ct e (← next (c.setSmall x))
  if let (true, [_, i, _]) := (Prim.strOp? f == some .nextFast, (match e with | .prim _ ys => ys.map (·.var) | _ => [])) then
    return .let x ty ct e (← next (nextFacts c x i true))
  if Prim.strOp? f == some .byteSize then return .let x ty ct e (← next (c.setSmall x))
  if let some m := ((Prim.convOp? f).bind fun (s, d) => if d == .nat then s.max? else none).filter (· ≤ smallMaxOn c.bits) then
    return .let x ty ct e (← next (c.setMax x m))
  return .let x ty ct e (← next c)

private def letStep (decl : Lean.Name) (c : Ctx) (x : Var) (ty : Place.TL) (ct : Bool) (e : Expr) (k : Code) (next : Ctx → M Code) : M Code := do
  let c := letCtx c x e
  let next := if c.dirty || c.deopt.isNone || c.replays e then next else fun c' => next { c' with dirty := true }
  let cx : LetCx := { decl, c, x, ty, ct, e, k, next }
  if let .prim g [a] := e then
    if let some r := (← convSt cx g a) then return r
  match e with
  | .lit (.nat n) => return .let x ty ct e (← next { c.setMax x n with minv := c.minv.insert x n })
  | .lit (.bool b) => return .let x ty ct e (← next { c with vals := c.vals.insert x (if b then 1 else 0) })
  | .var y => varSt cx y
  | .prim f [a, b] => binSt cx f a b
  | .call g xs => callSt cx g xs
  | .ctor _ size _ _ fs => ctorSt cx size fs
  | .proj (.obj i) y => projSt cx i y
  | .prim f _ => primSt cx f
  | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. | .lit (.int ..) | .lit (.f64 ..) | .lit (.f32 ..) | .lit (.erased ..) | .lit (.str ..) | .lit (.boxed ..) | .lit (.static ..) | .proj .. => return .let x ty ct e (← next c)
  | .op .. => return .let x ty ct e (← next c)

private def Ctx.tail? (c : Ctx) (x : Var) : Option (Var × Int) :=
  match c.rel.getD x [] with
  | [] => some (x, 0)
  | [(y, d)] => if (c.rel.getD y []).isEmpty then some (y, d) else none
  | _ => none

private def Ctx.joinTail (c : Ctx) (p : Var) (i : Nat) (js : List (Ctx × List Var)) : Option Ctx := do
  guard (!c.rel.contains p && !c.tails.hasParent p && !c.tails.isParent p)
  guard (js.any fun (cj, xs) => xs[i]?.any fun x => (cj.rel.getD x []).isEmpty)
  let (a, xs) :: rest := js | none
  let arg ← xs[i]?
  let init ← a.tail? arg
  let (y, d) ← rest.foldlM (init := init) fun acc (cj, ys) => do
    let x ← ys[i]?
    let q ← cj.tail? x
    c.tails.common acc q
  guard (p != y && (c.rel.getD y []).isEmpty)
  let tails := c.tails.insert p y d (c.direct y) (smaller (c.direct y) (c.tails.limit y))
  let c := { c with tails }
  return if c.levels.isEmpty then c else c.propagate [p]

private def jpCtxWith (meet : Ctx → Ctx → Ctx) (decl : Lean.Name) (c : Ctx) (j : JoinId)
    (ps : List (Var × Place.TL)) (body : Code) (js : List (Ctx × List Var)) : M (Option Ctx) := do
  let slowEntry := match ps, body with
    | [], .let _ _ _ (.call g _) (.ret _) => g == slowName decl
    | _, _ => false
  if js.isEmpty && !slowEntry then
    record decl s!"jp {j}" "" .dropped "never jumped to"
    return none
  let cb := match js.map (·.1) with | d :: ds => ds.foldl meet d | [] => c
  let cb := if cb.dirty || cb.deopt.isNone || !body.jumpsTo j then cb else
    { cb with dirty := body.any fun | .let _ _ _ e _ => !cb.replays e | _ => false }
  let cb := match js with
    | (c1, xs1) :: rest => ps.zipIdx.foldl (init := cb) fun cb ((p, _), i) =>
        (xs1[i]?.map c1.fieldUbs |>.getD []).foldl (init := cb) fun cb (k, l) =>
          match rest.foldl (init := some l) (fun acc (cj, xs) => match acc with
              | some [] => some []
              | some l => ((xs[i]?.bind (cj.fieldUbsAt · k))).map (meetRel l ·)
              | none => none) with
          | some r@(_ :: _) => { cb with frel := cb.frel.insert (p, k) r }
          | _ => cb
    | [] => cb
  let bs := ps.zipIdx.map fun (_, i) =>
    js.foldl (init := some 0) fun acc (cj, xs) => acc.bind fun m => (xs[i]?.bind cj.bound).map (max m ·)
  let shared := js.all (fun (cj, _) => cb.tails.same cj.tails) &&
    ps.all (fun (p, _) => !cb.tails.isParent p && !cb.tails.hasParent p)
  let cb := ps.zipIdx.foldl (init := cb) fun cb ((p, _), i) =>
    match if shared then cb.joinTail p i js else none with
    | some ctx => ctx
    | none =>
      let r := js.foldl (init := none) fun acc (cj, xs) =>
        match acc with
        | some [] => some []
        | _ =>
          let l := (xs[i]?.map fun x => cj.relative [(x, 0)]).getD []
          some (match acc with | some a => meetRel a l | none => l)
      match r with
      | some l@(_ :: _) => cb.putRel p l
      | _ => cb
  let cb := match js with
    | (c0, xs0) :: rest =>
        ps.zipIdx.foldl (init := cb) fun cb ((p, _), i) => match xs0[i]? with
          | some x0 =>
            let c0 := if c0.tails.isParent x0 then c0.expand else c0
            (c0.into.getD x0 []).foldl (init := cb) fun cb w =>
              match (c0.rel[w]?.getD []).find? (·.1 == x0) with
              | some (_, d0) =>
                match rest.foldl (init := some d0) (fun acc (cj, xs) => acc.bind fun d =>
                    let cj := if cj.tails.hasParent w then cj.expand else cj
                    ((cj.rel[w]?.getD []).find? (·.1 == xs[i]?.getD 0)).map fun (_, e) => max d e) with
                | some d => cb.addRel w p d
                | none => cb
              | none => cb
          | none => cb
    | [] => cb
  let cb := ps.zipIdx.foldl (init := cb) fun cb ((p, _), i) =>
    match js.map (fun (cj, xs) => (xs[i]?.bind (cj.cols[·]?)).getD []) with
    | l :: rest => (match rest.foldl (fun acc l' => acc.filter l'.contains) l with | [] => cb | r => { cb with cols := cb.cols.insert p r })
    | [] => cb
  let c' := (ps.zip bs).foldl (fun c ((p, _), b) => match b with | some m => c.setMax p m | none => c) cb
  return some c'

def jpCtx := jpCtxWith Ctx.meet

instance (priority := low) : MonadStateOf (Std.HashMap JoinId (List (Ctx × List Var))) M where
  get := return (← getThe St).jumps
  set t := modifyThe St fun s => { s with jumps := t }
  modifyGet f := modifyGetThe St fun s => let (a, t) := f s.jumps; (a, { s with jumps := t })

def go (decl : Lean.Name) : Analysis M Ctx (List (Ctx × List Var)) Code where
  node c n fc := match fc with
    | .let x ty ct e (k0, k) => letStep decl c x ty ct e k0 k
    | .cases x alts dflt => do
      if let some t := c.vals[x.var]? then
        if let some (a0, a) := alts.lookup t <|> dflt then
          note decl x "cases" .folded s!"tag {t} already decided"
          let a' ← a c
          return if alts.any (·.1 == t) && projects x a0 then .cases x [(t, a')] none else a'
      let ops := match c.cmps[x.var]? with
        | some (_, a, b) => [a, b] ++ [a, b].flatMap fun v => match c.subs[v]? with | some (s, t) => [s, t] | none => []
        | none => []
      return .cases x (← alts.mapM fun ta => do
          let c' := c.learn x ta.1
          return (ta.1, ← assumeSmall c c' ops (← ta.2.2 c')))
        (← dflt.mapM (·.2 c))
    | .inc x n (_, k) => return .inc x n (← k c)
    | .dec x (_, k) => return .dec x (← k c)
    | .ret x => do
      let sm := match c.shapes[x.var]? with
        | some sm => sm
        | none => if c.small x then .nat else .unk
      modify fun s => { s with rets := s.rets.push sm }
      return .ret x
    | .unreachable | .jp .. | .jmp .. => return n
  jump c j xs js := pure (some ((c, xs.map (·.var)) :: js.getD []), .jmp j xs)
  jp := Analysis.once (fun c p _ js => jpCtxWith (Ctx.meetSince c) decl c p.j p.ps p.body (js.getD []))
    (fun _ p k' b' => pure (match b' with | some b' => .jp p.j p.ps p.ct b' k' | none => k'))

def natPosOf (p : Program) : Std.HashMap Lean.Name (List Nat) :=
  p.decls.foldl (init := {}) fun m d => m.insert d.name ((List.range d.formals.length).filter fun i => d.nats.contains d.formals[i]!.x)

def declSum (bits : Nat) (natPos : Std.HashMap Lean.Name (List Nat)) (sums : Std.HashMap Lean.Name Sum) (d : Decl) : Sum :=
  let start := Decl.firstVar d
  let np := natPos[d.name]?.getD []
  let pv (i : Nat) : Var := ((d.formals[i]?).map (·.x)).getD 0
  let cmpUses := Thunk.mk fun _ => CmpUses.collect d.body
  let run (es : List Entry) : Code × St :=
    let rl := es.foldl (init := ({} : Relations)) fun m e => match e with
      | .le p j => m.insert (pv p) (relInsert (m[pv p]?.getD []) (pv j) 0) | _ => m
    let c : Ctx := { bits, cmpUses, sums, natPos, rel := rl, into := intoOf rl, cl := clOf rl, maxv := d.nats.foldl (fun m x => m.insert x (smallMaxOn bits)) {} }
    ((go d.name).run c.start d.body).run { next := start }
  let es0 : List Entry := np.flatMap fun p => (np.filter (· != p)).map (Entry.le p)
  let settle (s : List Entry × St) : Fix.Step (List Entry × St) :=
    let es' := s.1.filter fun e => s.2.selfCtxs.all fun (cc, xs) => e.holds cc xs
    if es' == s.1 then .stop s else .next (es', (run es').2)
  let (es, st) := match Fix.iterate settle (es0.length + 1) (es0, (run es0).2) with
    | .converged s | .fuelOut s => s
  let new := st.rets.foldl Sum.comb (sums[d.name]?.getD .top)
  match new, sums[d.name]? with
  | .ctor fs rs _, some (.ctor _ _ old) => .ctor fs rs (es.filter old.contains)
  | .ctor fs rs _, _ => .ctor fs rs es
  | .nat _, some (.nat old) => .nat (es.filter old.contains)
  | .nat _, _ => .nat es
  | .top, _ => if es.isEmpty then .top else .nat es
  | n, _ => n

def summaries (bits : Nat) (p : Program) (cols := true) : Std.HashMap Lean.Name Sum × Std.HashMap Lean.Name (List Nat) × Bool :=
  let natPos := natPosOf p
  let byName : Std.HashMap Lean.Name Decl := p.declMap
  let nodes : Array Decl := (Graph.order p.callGraph (p.decls.map (·.name))).filterMap (byName[·]?)
  let reads (i : Nat) : List Lean.Name := match nodes[i]? with
    | some d => d.body.callees
    | none => []
  let step (sums : Std.HashMap Lean.Name Sum) (i : Nat) : Std.HashMap Lean.Name Sum × List Lean.Name := Id.run do
    let some d := nodes[i]? | return (sums, [])
    let new := declSum bits natPos sums d
    if new != sums[d.name]?.getD .top then (sums.insert d.name new, [d.name]) else (sums, [])
  match Fix.worklist nodes.size reads step (4 * p.decls.length + 4) (p.decls.foldl (init := {}) fun m d => m.insert d.name Sum.top) with
  | .converged sums => (sums, natPos, cols)
  | .fuelOut _ => ({}, natPos, cols)

end Hpl.Narrow
