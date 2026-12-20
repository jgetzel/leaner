import Std.Data.HashMap
import Std.Data.TreeMap

structure Rec where
  id : Nat
  xs : Array Nat
  deriving Inhabited

structure Player where
  name : String
  inv : Array Nat
  deriving Inhabited

structure World where
  tick : Nat
  players : Array Player

structure S where
  n : Nat
  xs : Array Nat
  ys : Array Nat

inductive Sh where
  | a (xs : Array Nat)
  | b (n : Nat) (ys : Array Nat)
  deriving Inhabited

def mkXs (k s : Nat) : Array Nat := (Array.range k).map (· + s)
def sumXs (xs : Array Nat) : Nat := xs.foldl (· + ·) 0

def runElem (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Array Nat) := (Array.range m).map (mkXs k)
  for t in [0:n] do
    let i := t % m
    let d := a[i]!
    a := a.set! i (d.set! (t % k) t)
  return a.foldl (fun s d => s + sumXs d) 0

def runElemRec (m k n : Nat) : Nat := Id.run do
  let mut a : Array Rec := (Array.range m).map fun i => { id := i, xs := mkXs k i }
  for t in [0:n] do
    let i := t % m
    let d := a[i]!
    a := a.set! i { d with xs := d.xs.set! (t % k) t }
  return a.foldl (fun s d => s + sumXs d.xs) 0

def runModify (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Array Nat) := (Array.range m).map (mkXs k)
  for t in [0:n] do
    a := a.modify (t % m) (·.set! (t % k) t)
  return a.foldl (fun s d => s + sumXs d) 0

def runNested (m k n : Nat) : Nat := Id.run do
  let mut w : World := { tick := 0, players := (Array.range m).map fun i => { name := toString i, inv := mkXs k i } }
  for t in [0:n] do
    let i := t % m
    let p := w.players[i]!
    w := { w with players := w.players.set! i { p with inv := p.inv.set! (t % k) t } }
  return w.players.foldl (fun s p => s + sumXs p.inv) 0

@[noinline] def touch (d : Array Nat) (j v : Nat) : Array Nat := d.set! j v

def runViaFn (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Array Nat) := (Array.range m).map (mkXs k)
  for t in [0:n] do
    let i := t % m
    a := a.set! i (touch a[i]! (t % k) t)
  return a.foldl (fun s d => s + sumXs d) 0

def runField (_m k n : Nat) : Nat := Id.run do
  let mut s : S := { n := 0, xs := mkXs k 0, ys := mkXs k 1 }
  for t in [0:n] do
    s := { s with xs := s.xs.set! (t % k) t }
  return s.n + sumXs s.xs + sumXs s.ys

@[noinline] def stepS (s : S) (j v : Nat) : S := { s with xs := s.xs.set! j v, n := s.n + 1 }

def runFieldFn (_m k n : Nat) : Nat := Id.run do
  let mut s : S := { n := 0, xs := mkXs k 0, ys := mkXs k 1 }
  for t in [0:n] do
    s := stepS s (t % k) t
  return s.n + sumXs s.xs + sumXs s.ys

def mkH (m k : Nat) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut h : Std.HashMap Nat (Array Nat) := {}
  for i in [0:m] do h := h.insert i (mkXs k i)
  return h

def runHFind (m k n : Nat) : Nat := Id.run do
  let mut h := mkH m k
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some d => h := h.insert i (d.set! (t % k) t)
    | none => pure ()
  return h.fold (fun s _ d => s + sumXs d) 0

def runHModify (m k n : Nat) : Nat := Id.run do
  let mut h := mkH m k
  for t in [0:n] do
    h := h.modify (t % m) (·.set! (t % k) t)
  return h.fold (fun s _ d => s + sumXs d) 0

def runHAlter (m k n : Nat) : Nat := Id.run do
  let mut h := mkH m k
  for t in [0:n] do
    h := h.alter (t % m) (·.map (·.set! (t % k) t))
  return h.fold (fun s _ d => s + sumXs d) 0

def mkT (m k : Nat) : Std.TreeMap Nat (Array Nat) := Id.run do
  let mut h : Std.TreeMap Nat (Array Nat) := {}
  for i in [0:m] do h := h.insert i (mkXs k i)
  return h

def runTFind (m k n : Nat) : Nat := Id.run do
  let mut h := mkT m k
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some d => h := h.insert i (d.set! (t % k) t)
    | none => pure ()
  return h.foldl (fun s _ d => s + sumXs d) 0

def runTModify (m k n : Nat) : Nat := Id.run do
  let mut h := mkT m k
  for t in [0:n] do
    h := h.modify (t % m) (·.set! (t % k) t)
  return h.foldl (fun s _ d => s + sumXs d) 0

def runTAlter (m k n : Nat) : Nat := Id.run do
  let mut h := mkT m k
  for t in [0:n] do
    h := h.alter (t % m) (·.map (·.set! (t % k) t))
  return h.foldl (fun s _ d => s + sumXs d) 0

def runHRec (m k n : Nat) : Nat := Id.run do
  let mut h : Std.HashMap Nat Rec := {}
  for i in [0:m] do h := h.insert i { id := i, xs := mkXs k i }
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some r => h := h.insert i { r with xs := r.xs.set! (t % k) t }
    | none => pure ()
  return h.fold (fun s _ r => s + sumXs r.xs) 0

def runOpt (_m k n : Nat) : Nat := Id.run do
  let mut o : Option (Array Nat) := some (mkXs k 0)
  for t in [0:n] do
    o := match o with
      | some d => some (d.set! (t % k) t)
      | none => none
  return (o.map sumXs).getD 0

def runSum (_m k n : Nat) : Nat := Id.run do
  let mut s : Sh := .b 0 (mkXs k 0)
  for t in [0:n] do
    s := match s with
      | .a xs => .b t (xs.set! (t % k) t)
      | .b _ ys => .a (ys.set! (t % k) t)
  return match s with
    | .a xs => sumXs xs
    | .b _ ys => sumXs ys

def runOptElem (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Option (Array Nat)) := (Array.range m).map fun i => some (mkXs k i)
  for t in [0:n] do
    let i := t % m
    match a[i]! with
    | some d => a := a.set! i (some (d.set! (t % k) t))
    | none => pure ()
  return a.foldl (fun s o => s + (o.map sumXs).getD 0) 0

def runElemRead (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Array Nat) := (Array.range m).map (mkXs k)
  for t in [0:n] do
    let i := t % m
    let d := a[i]!
    let e := a[(i + 1) % m]!
    a := a.set! i (d.set! (t % k) (t + e.size))
  return a.foldl (fun s d => s + sumXs d) 0

def runElemLoop (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Array Nat) := (Array.range m).map (mkXs k)
  for t in [0:n] do
    let i := t % m
    let mut d := a[i]!
    for j in [0:t % 4 + 1] do
      d := d.set! ((t + j) % k) t
    a := a.set! i d
  return a.foldl (fun s d => s + sumXs d) 0

def runNested2 (m k n : Nat) : Nat := Id.run do
  let mut g : Array (Array (Array Nat)) := (Array.range m).map fun i => (Array.range 4).map fun c => mkXs k (i + c)
  for t in [0:n] do
    let i := t % m
    let c := t % 4
    let row := g[i]!
    let cell := row[c]!
    g := g.set! i (row.set! c (cell.set! (t % k) t))
  return g.foldl (fun s row => row.foldl (fun s d => s + sumXs d) s) 0

def runElemQ (m k n : Nat) : Nat := Id.run do
  let mut a : Array (Array Nat) := (Array.range m).map (mkXs k)
  for t in [0:n] do
    let i := t % m
    if let some d := a[i]? then
      a := a.set! i (d.set! (t % k) t)
  return a.foldl (fun s d => s + sumXs d) 0

def runHErase (m k n : Nat) : Nat := Id.run do
  let mut h := mkH m k
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some d =>
      h := h.erase i
      h := h.insert i (d.set! (t % k) t)
    | none => pure ()
  return h.fold (fun s _ d => s + sumXs d) 0

def runHCount (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.HashMap Nat Nat := {}
  for t in [0:n] do
    let i := (t * 7) % m
    h := h.insert i (h.getD i 0 + 1)
  return h.fold (fun s i c => s + (i + 1) * c) 0

def runTCount (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.TreeMap Nat Nat := {}
  for t in [0:n] do
    let i := (t * 7) % m
    h := h.insert i (h.getD i 0 + 1)
  return h.foldl (fun s i c => s + (i + 1) * c) 0

def runHPush (m k n : Nat) : Nat := Id.run do
  let mut h := mkH m k
  for t in [0:n] do
    let i := t % m
    h := h.insert i ((h.getD i #[]).push t)
  return h.fold (fun s _ d => s + sumXs d) 0

def runHBoth (m k n : Nat) : Nat := Id.run do
  let mut h : Std.HashMap Nat (Array Nat) := {}
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some d => h := h.insert i (d.set! (t % k) t)
    | none => h := h.insert i (mkXs k i)
  return h.fold (fun s _ d => s + sumXs d) 0

def runHNest (m k n : Nat) : Nat := Id.run do
  let mut o : Std.HashMap Nat (Std.HashMap Nat (Array Nat)) := {}
  for i in [0:m] do
    let mut inner : Std.HashMap Nat (Array Nat) := {}
    for c in [0:4] do inner := inner.insert c (mkXs k (i + c))
    o := o.insert i inner
  for t in [0:n] do
    let i := t % m
    let c := t % 4
    match o[i]? with
    | some inner =>
      match inner[c]? with
      | some d => o := o.insert i (inner.insert c (d.set! (t % k) t))
      | none => pure ()
    | none => pure ()
  return o.fold (fun s _ inner => inner.fold (fun s _ d => s + sumXs d) s) 0

def runHVac (m k n : Nat) : Nat := Id.run do
  let mut h := mkH m k
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some d =>
      h := h.insert i #[]
      h := h.insert i (d.set! (t % k) t)
    | none => pure ()
  return h.fold (fun s _ d => s + sumXs d) 0

def runTVac (m k n : Nat) : Nat := Id.run do
  let mut h := mkT m k
  for t in [0:n] do
    let i := t % m
    match h[i]? with
    | some d =>
      h := h.insert i #[]
      h := h.insert i (d.set! (t % k) t)
    | none => pure ()
  return h.foldl (fun s _ d => s + sumXs d) 0

inductive Bst (β : Type) where
  | leaf
  | node (l : Bst β) (k : Nat) (v : β) (r : Bst β)

def Bst.find? : Bst β → Nat → Option β
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.find? x else if k < x then r.find? x else some v

def Bst.insert : Bst β → Nat → β → Bst β
  | .leaf, x, v => .node .leaf x v .leaf
  | .node l k w r, x, v =>
    if x < k then .node (l.insert x v) k w r else if k < x then .node l k w (r.insert x v) else .node l k v r

def Bst.fold (f : σ → Nat → β → σ) : σ → Bst β → σ
  | s, .leaf => s
  | s, .node l k v r => r.fold f (f (l.fold f s) k v)

def mkB (m k : Nat) : Bst (Array Nat) := Id.run do
  let mut b : Bst (Array Nat) := .leaf
  for i in [0:m] do b := b.insert ((i * 37) % m) (mkXs k ((i * 37) % m))
  return b

def runBFind (m k n : Nat) : Nat := Id.run do
  let mut b := mkB m k
  for t in [0:n] do
    let i := t % m
    match b.find? i with
    | some d => b := b.insert i (d.set! (t % k) t)
    | none => pure ()
  return b.fold (fun s _ d => s + sumXs d) 0

def runBVac (m k n : Nat) : Nat := Id.run do
  let mut b := mkB m k
  for t in [0:n] do
    let i := t % m
    match b.find? i with
    | some d =>
      b := b.insert i #[]
      b := b.insert i (d.set! (t % k) t)
    | none => pure ()
  return b.fold (fun s _ d => s + sumXs d) 0

def alFind? : List (Nat × β) → Nat → Option β
  | [], _ => none
  | (k, v) :: t, x => if k == x then some v else alFind? t x

def alInsert : List (Nat × β) → Nat → β → List (Nat × β)
  | [], x, v => [(x, v)]
  | (k, w) :: t, x, v => if k == x then (x, v) :: t else (k, w) :: alInsert t x v

def runAFind (m k n : Nat) : Nat := Id.run do
  let mut l : List (Nat × Array Nat) := []
  for i in [0:m] do l := alInsert l i (mkXs k i)
  for t in [0:n] do
    let i := t % m
    match alFind? l i with
    | some d => l := alInsert l i (d.set! (t % k) t)
    | none => pure ()
  return l.foldl (fun s (_, d) => s + sumXs d) 0

def runAVac (m k n : Nat) : Nat := Id.run do
  let mut l : List (Nat × Array Nat) := []
  for i in [0:m] do l := alInsert l i (mkXs k i)
  for t in [0:n] do
    let i := t % m
    match alFind? l i with
    | some d =>
      l := alInsert l i #[]
      l := alInsert l i (d.set! (t % k) t)
    | none => pure ()
  return l.foldl (fun s (_, d) => s + sumXs d) 0

inductive Walk (γ : Type) where
  | found (c : γ)
  | absent (c : γ)

def Walk.out : Walk γ → γ
  | .found c | .absent c => c

open Std.DHashMap.Internal in
@[specialize] def bumpL (k : Nat) (g : β → β) : AssocList Nat (fun _ => β) → Walk (AssocList Nat (fun _ => β))
  | .nil => .absent .nil
  | .cons k' v l =>
    if k' == k then .found (.cons k (g v) l) else
      match bumpL k g l with
      | .found l' => .found (.cons k' v l')
      | .absent l' => .absent (.cons k' v l')

open Std.DHashMap.Internal in
@[specialize] def hUpd (r : Std.DHashMap.Raw Nat (fun _ => β)) (k : Nat) (g : β → β) (d : Option β) :
    Std.DHashMap.Raw Nat (fun _ => β) :=
  let ⟨size, buckets⟩ := r
  if hm : 0 < buckets.size then
    let ⟨i, h⟩ := mkIdx buckets.size hm (hash k)
    let bkt := buckets[i]
    let buckets' := buckets.uset i .nil h
    have h' : i.toNat < buckets'.size := by simpa [buckets'] using h
    match bumpL k g bkt with
    | .found b => ⟨size, buckets'.uset i b h'⟩
    | .absent b => match d with
      | none => ⟨size, buckets'.uset i b h'⟩
      | some d =>
        let buckets'' := buckets'.uset i (.cons k (g d) b) h'
        (Raw₀.expandIfNecessary ⟨⟨size + 1, buckets''⟩, by simpa [buckets'', buckets'] using hm⟩).1
  else ⟨size, buckets⟩

def sumHR (r : Std.DHashMap.Raw Nat (fun _ => β)) (f : Nat → Nat → β → Nat) : Nat :=
  let rec go : Std.DHashMap.Internal.AssocList Nat (fun _ => β) → Nat → Nat
    | .nil, s => s
    | .cons k v l, s => go l (f s k v)
  r.buckets.foldl (fun s b => go b s) 0

def runHCountR (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.DHashMap.Raw Nat (fun _ => Nat) := ({} : Std.HashMap Nat Nat).inner.inner
  for t in [0:n] do
    let i := (t * 7) % m
    h := h.insert i (Std.DHashMap.Raw.Const.getD h i 0 + 1)
  return sumHR h fun s i c => s + (i + 1) * c

def runHCount1 (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.DHashMap.Raw Nat (fun _ => Nat) := ({} : Std.HashMap Nat Nat).inner.inner
  for t in [0:n] do
    h := hUpd h ((t * 7) % m) (· + 1) (some 0)
  return sumHR h fun s i c => s + (i + 1) * c

def runHFind1 (m k n : Nat) : Nat := Id.run do
  let mut h := (mkH m k).inner.inner
  for t in [0:n] do
    h := hUpd h (t % m) (·.set! (t % k) t) none
  return sumHR h fun s _ d => s + sumXs d

open Std.DTreeMap.Internal in
@[specialize] def tIns (k : Nat) (g : β → β) (d : β) : Impl Nat (fun _ => β) → Impl Nat (fun _ => β)
  | .leaf => .inner 1 k (g d) .leaf .leaf
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt => Impl.balanceL! k' v' (tIns k g d l) r
    | .gt => Impl.balanceR! k' v' l (tIns k g d r)
    | .eq => .inner sz k (g v') l r

open Std.DTreeMap.Internal in
@[specialize] def tSet (k : Nat) (g : β → β) : Impl Nat (fun _ => β) → Walk (Impl Nat (fun _ => β))
  | .leaf => .absent .leaf
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt => match tSet k g l with
      | .found l' => .found (Impl.balanceL! k' v' l' r)
      | .absent l' => .absent (.inner sz k' v' l' r)
    | .gt => match tSet k g r with
      | .found r' => .found (Impl.balanceR! k' v' l r')
      | .absent r' => .absent (.inner sz k' v' l r')
    | .eq => .found (.inner sz k (g v') l r)

open Std.DTreeMap.Internal in
@[specialize] def tBump (k : Nat) (g : β → β) : Impl Nat (fun _ => β) → Walk (Impl Nat (fun _ => β))
  | .leaf => .absent .leaf
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt => match tBump k g l with
      | .found l' => .found (.inner sz k' v' l' r)
      | .absent l' => .absent (.inner sz k' v' l' r)
    | .gt => match tBump k g r with
      | .found r' => .found (.inner sz k' v' l r')
      | .absent r' => .absent (.inner sz k' v' l r')
    | .eq => .found (.inner sz k (g v') l r)

def runTCountR (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.DTreeMap.Internal.Impl Nat (fun _ => Nat) := ({} : Std.TreeMap Nat Nat).inner.inner
  for t in [0:n] do
    let i := (t * 7) % m
    h := h.insert! i (Std.DTreeMap.Internal.Impl.Const.getD h i 0 + 1)
  return h.foldl (fun s i c => s + (i + 1) * c) 0

def runTCount1 (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.DTreeMap.Internal.Impl Nat (fun _ => Nat) := ({} : Std.TreeMap Nat Nat).inner.inner
  for t in [0:n] do
    h := tIns ((t * 7) % m) (· + 1) 0 h
  return h.foldl (fun s i c => s + (i + 1) * c) 0

def runTCount1M (m _k n : Nat) : Nat := Id.run do
  let mut h : Std.DTreeMap.Internal.Impl Nat (fun _ => Nat) := ({} : Std.TreeMap Nat Nat).inner.inner
  for t in [0:n] do
    let i := (t * 7) % m
    h := match tBump i (· + 1) h with
      | .found h' => h'
      | .absent h' => h'.insert! i 1
  return h.foldl (fun s i c => s + (i + 1) * c) 0

def runTFind1 (m k n : Nat) : Nat := Id.run do
  let mut h := (mkT m k).inner.inner
  for t in [0:n] do
    h := (tSet (t % m) (·.set! (t % k) t) h).out
  return h.foldl (fun s _ d => s + sumXs d) 0

def Bst.upd (x : Nat) (g : β → β) (d : β) : Bst β → Bst β
  | .leaf => .node .leaf x (g d) .leaf
  | .node l k v r =>
    if x < k then .node (l.upd x g d) k v r else if k < x then .node l k v (r.upd x g d) else .node l k (g v) r

def Bst.set1 (x : Nat) (g : β → β) : Bst β → Walk (Bst β)
  | .leaf => .absent .leaf
  | .node l k v r =>
    if x < k then
      match l.set1 x g with
      | .found l' => .found (.node l' k v r)
      | .absent l' => .absent (.node l' k v r)
    else if k < x then
      match r.set1 x g with
      | .found r' => .found (.node l k v r')
      | .absent r' => .absent (.node l k v r')
    else .found (.node l k (g v) r)

def runBCount (m _k n : Nat) : Nat := Id.run do
  let mut b : Bst Nat := .leaf
  for t in [0:n] do
    let i := (t * 7) % m
    b := b.insert i ((b.find? i).getD 0 + 1)
  return b.fold (fun s i c => s + (i + 1) * c) 0

def runBCount1 (m _k n : Nat) : Nat := Id.run do
  let mut b : Bst Nat := .leaf
  for t in [0:n] do
    b := b.upd ((t * 7) % m) (· + 1) 0
  return b.fold (fun s i c => s + (i + 1) * c) 0

def runBFind1 (m k n : Nat) : Nat := Id.run do
  let mut b := mkB m k
  for t in [0:n] do
    b := (b.set1 (t % m) (·.set! (t % k) t)).out
  return b.fold (fun s _ d => s + sumXs d) 0

@[noinline] def keepPush (rows : Array Nat) (r : Nat) : Except String (Array Nat) := pure (rows.push r)

@[noinline] def eachRow {τ : Type} (n : Nat) (emit : τ → Nat → Except String τ) (init : τ) : Except String τ := do
  let mut st := init
  for i in [0:n] do
    st ← emit st i
  return st

@[noinline] def driveRows {σ : Type} (n : Nat) (init : σ) (put : σ → (Unit → Except String Nat) → Except String σ) : Except String σ :=
  eachRow n (fun st i => put st (fun _ => pure i)) init

@[noinline] def foldRows {σ : Type} (off : Nat) (emit : σ → Nat → Except String σ) (init : σ) (n : Nat) : Except String σ := do
  let take (st : σ × Nat) (row : Unit → Except String Nat) : Except String (σ × Nat) := do
    if st.2 < off then return (st.1, st.2 + 1)
    return (← emit st.1 (← row ()), st.2 + 1)
  return (← driveRows n (init, 0) take).1

def runHandoff (_m k n : Nat) : Nat :=
  match foldRows 0 keepPush (mkXs k 0) n with
  | .ok a => sumXs a
  | .error _ => 0

def main (args : List String) : IO Unit := do
  let [mode, m, k, n] := args | throw (IO.userError "usage: InPlace MODE M K N")
  let (m, k, n) := (m.toNat!, k.toNat!, n.toNat!)
  let r ← match mode with
    | "elem" => pure (runElem m k n)
    | "elemrec" => pure (runElemRec m k n)
    | "modify" => pure (runModify m k n)
    | "nested" => pure (runNested m k n)
    | "viafn" => pure (runViaFn m k n)
    | "field" => pure (runField m k n)
    | "fieldfn" => pure (runFieldFn m k n)
    | "hfind" => pure (runHFind m k n)
    | "hmodify" => pure (runHModify m k n)
    | "halter" => pure (runHAlter m k n)
    | "tfind" => pure (runTFind m k n)
    | "tmodify" => pure (runTModify m k n)
    | "talter" => pure (runTAlter m k n)
    | "hrec" => pure (runHRec m k n)
    | "opt" => pure (runOpt m k n)
    | "sum" => pure (runSum m k n)
    | "optelem" => pure (runOptElem m k n)
    | "elemread" => pure (runElemRead m k n)
    | "elemloop" => pure (runElemLoop m k n)
    | "nested2" => pure (runNested2 m k n)
    | "elemq" => pure (runElemQ m k n)
    | "herase" => pure (runHErase m k n)
    | "hcount" => pure (runHCount m k n)
    | "tcount" => pure (runTCount m k n)
    | "hpush" => pure (runHPush m k n)
    | "hboth" => pure (runHBoth m k n)
    | "hnest" => pure (runHNest m k n)
    | "hvac" => pure (runHVac m k n)
    | "tvac" => pure (runTVac m k n)
    | "bfind" => pure (runBFind m k n)
    | "bvac" => pure (runBVac m k n)
    | "afind" => pure (runAFind m k n)
    | "avac" => pure (runAVac m k n)
    | "hcountr" => pure (runHCountR m k n)
    | "hcount1" => pure (runHCount1 m k n)
    | "hfind1" => pure (runHFind1 m k n)
    | "tcountr" => pure (runTCountR m k n)
    | "tcount1" => pure (runTCount1 m k n)
    | "tcount1m" => pure (runTCount1M m k n)
    | "tfind1" => pure (runTFind1 m k n)
    | "bcount" => pure (runBCount m k n)
    | "bcount1" => pure (runBCount1 m k n)
    | "bfind1" => pure (runBFind1 m k n)
    | "handoff" => pure (runHandoff m k n)
    | _ => throw (IO.userError s!"unknown mode {mode}")
  IO.println r
