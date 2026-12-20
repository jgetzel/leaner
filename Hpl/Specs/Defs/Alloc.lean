module

public import HplRt.AllocGeo
public import HplRt.Span

@[expose] public section

namespace HplRt.Mem

def rootBytes : USize := 4096

end HplRt.Mem

namespace HplRt.Alloc

def slotSize (s : USize) : USize :=
  if s ≤ 1024 then s else if s ≤ 1120 then 1024 + (s - 1024) * 32 else 4096 + (s - 1120) * 128

end HplRt.Alloc

namespace Hpl.Alloc
open HplRt.Mem HplRt.Alloc

def RegionOk (r : Region) : Prop :=
  r.1.toNat % 65536 = 0 ∧ r.2.toNat % 65536 = 0 ∧ 0 < r.1.toNat ∧ 0 < r.2.toNat ∧ r.1.toNat + r.2.toNat ≤ USize.size

def Disj (r s : Region) : Prop := r.1.toNat + r.2.toNat ≤ s.1.toNat ∨ s.1.toNat + s.2.toNat ≤ r.1.toNat

def SrcOk (m : Mem) : Prop :=
  ∀ (k : Nat) (got : List Region) (n : USize), n.toNat % 65536 = 0 → 0 < n.toNat →
    (∀ r ∈ got, RegionOk r ∧ Disj r (m.root, rootBytes)) → got.Pairwise Disj → m.src k got n ≠ 0 →
    RegionOk (m.src k got n, n) ∧ (∀ r ∈ got, Disj (m.src k got n, n) r) ∧ Disj (m.src k got n, n) (m.root, rootBytes)

def Covered (got : List Region) (r : Region) : Prop :=
  ∀ x : Nat, r.1.toNat ≤ x → x < r.1.toNat + r.2.toNat → ∃ q ∈ got, q.1.toNat ≤ x ∧ x < q.1.toNat + q.2.toNat

def RootOk (m : Mem) : Prop := m.root.toNat % 8 = 0 ∧ 0 < m.root.toNat ∧ m.root.toNat + 4096 ≤ USize.size

def Start (m : Mem) : Prop :=
  SrcOk m ∧ RootOk m ∧ m.got = [] ∧ m.tls = m.root + rootEmpty ∧ ∀ k : Nat, k < 4096 → m.bytes (m.root + USize.ofNat k) = 0

def ValidSlot (s : USize) : Prop := s.toNat % 8 = 0 ∧ 8 ≤ s.toNat ∧ s.toNat ≤ 1216

structure Ghost where
  heap : USize
  pages : List USize
  chunks : List Region
  cur : USize
  left : USize
  larges : List Region
  slot : USize → USize
  free : USize → List USize
  used : USize → List USize
  cut : USize → Nat
  queue : USize → List USize
  empties : List USize
  taken : List Region
  spans : List Region
  clean : List Region
  dirty : USize

def cap (s : USize) : Nat := (65536 - 64) / (slotSize s).toNat

def IsBlock (g : Ghost) (p b : USize) : Prop :=
  ∃ i : Nat, i < g.cut p ∧ b.toNat = p.toNat + 64 + i * (slotSize (g.slot p)).toNat

def succ : List USize → USize → USize
  | [], _ => 0
  | a :: l, x => if a = x then l.headD 0 else succ l x

def pred : List USize → USize → USize
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: l, x => if b = x then a else pred (b :: l) x

def headOff (g : Ghost) (s : USize) : USize :=
  match g.queue s with
  | [] => 0
  | p :: _ => p - g.heap

def freshVal (g : Ghost) (p : USize) : USize :=
  if g.cut p = cap (g.slot p) then 0 else USize.ofNat (p.toNat + 64 + g.cut p * (slotSize (g.slot p)).toNat)

def nextVal (g : Ghost) (p : USize) : USize :=
  if p ∈ g.queue (g.slot p) then succ (g.queue (g.slot p)) p else succ g.empties p

def IsHead (g : Ghost) (p : USize) : Prop := (g.queue (g.slot p)).head? = some p

instance (g : Ghost) (p : USize) : Decidable (IsHead g p) := inferInstanceAs (Decidable (_ = _))

def usedW (g : Ghost) (p : USize) : Option USize :=
  if IsHead g p then none else some (USize.ofNat (g.used p).length)

def nextW (g : Ghost) (p : USize) : Option USize :=
  if p ∈ g.queue (g.slot p) ∨ p ∈ g.empties then some (nextVal g p) else none

def prevW (g : Ghost) (p : USize) : Option USize :=
  if p ∈ g.queue (g.slot p) ∧ ¬ IsHead g p then some (pred (g.queue (g.slot p)) p) else none

def hv (g : Ghost) (p o : USize) : Option USize :=
  if o = pFree then some ((g.free p).headD 0)
  else if o = oOwner then some g.heap
  else if o = oSlot then some (g.slot p)
  else if o = oSize then some (slotSize (g.slot p))
  else if o = pFresh then some (freshVal g p)
  else if o = pUsed then usedW g p
  else if o = pNext then nextW g p
  else if o = pPrev then prevW g p
  else none

structure Pool (m : Mem) (taken spans : List Region) : Prop where
  src : SrcOk m
  root : RootOk m
  gotOk : ∀ r ∈ m.got, RegionOk r ∧ Disj r (m.root, rootBytes)
  gotDisj : m.got.Pairwise Disj
  ok : ∀ r ∈ taken ++ spans, RegionOk r ∧ Covered m.got r
  disj : (taken ++ spans).Pairwise Disj
  sorted : spans.Pairwise (fun a b => a.1.toNat + a.2.toNat ≤ b.1.toNat)

def Sorted (L : List Region) : Prop := L.Pairwise (fun a b => a.1.toNat + a.2.toNat ≤ b.1.toNat)

def spanSum (L : List Region) : Nat := (L.map (·.2.toNat)).sum

def DirtyOk (D : List Region) (d : USize) : Prop := d.toNat = spanSum D ∧ d.toNat ≤ HplRt.Span.dirtyMax.toNat

inductive ListCell (h : USize) (L : List Region) : USize → USize → Prop
  | head : ListCell h L h ((L.head?.map (·.1)).getD 0)
  | next (i : Nat) (s : Region) : L[i]? = some s → ListCell h L s.1 ((L[i + 1]?.map (·.1)).getD 0)
  | size (i : Nat) (s : Region) : L[i]? = some s → ListCell h L (s.1 + HplRt.Span.sSize) s.2

inductive PoolCell (root : USize) (spans clean : List Region) (dirty : USize) : USize → USize → Prop
  | dlist (a v : USize) : ListCell (root + HplRt.Span.rHead) spans a v → PoolCell root spans clean dirty a v
  | clist (a v : USize) : ListCell (root + HplRt.Span.rClean) clean a v → PoolCell root spans clean dirty a v
  | lock : PoolCell root spans clean dirty (root + HplRt.Span.rLock) 0
  | dirty : PoolCell root spans clean dirty (root + HplRt.Span.rDirty) dirty

inductive Cell (g : Ghost) (root : USize) : USize → USize → Prop
  | orphans : Cell g root (root + rOrphans) 0
  | rzero : Cell g root (root + rootEmpty) 0
  | empty (s : USize) : ValidSlot s → Cell g root (root + rootEmpty + s) 0
  | hzero : g.heap ≠ 0 → Cell g root g.heap 0
  | remote : g.heap ≠ 0 → Cell g root (g.heap + hRemote) 0
  | head (s : USize) : g.heap ≠ 0 → ValidSlot s → Cell g root (g.heap + s) (headOff g s)
  | cur : g.heap ≠ 0 → Cell g root (g.heap + hCur) g.cur
  | left : g.heap ≠ 0 → Cell g root (g.heap + hLeft) g.left
  | hempty : g.heap ≠ 0 → Cell g root (g.heap + hEmpty) (g.empties.headD 0)
  | pw (p o v : USize) : p ∈ g.pages → hv g p o = some v → Cell g root (p + o) v
  | link (p : USize) (i : Nat) (b : USize) : p ∈ g.pages → (g.free p)[i]? = some b → Cell g root b ((g.free p).getD (i + 1) 0)
  | lowner (r : Region) : r ∈ g.larges → Cell g root (r.1 + oOwner) 0
  | lsize (r : Region) : r ∈ g.larges → Cell g root (r.1 + oSize) (r.2 - hdr)
  | lbytes (r : Region) : r ∈ g.larges → Cell g root (r.1 + oBytes) r.2
  | pool (a v : USize) : PoolCell root g.spans g.clean g.dirty a v → Cell g root a v

structure Geo (m : Mem) (g : Ghost) : Prop where
  pool : Pool m (g.clean ++ g.taken) g.spans
  cleanSorted : Sorted g.clean
  dirtySum : DirtyOk g.spans g.dirty
  tls : m.tls = if g.heap = 0 then m.root + rootEmpty else g.heap
  heapGot : g.heap ≠ 0 → (g.heap, pageAlign) ∈ g.taken
  noHeap : g.heap = 0 → g.pages = []
  pageGot : ∀ p ∈ g.pages, (∃ c ∈ g.chunks, c.1.toNat ≤ p.toNat ∧ p.toNat + 65536 ≤ c.1.toNat + c.2.toNat) ∧ ValidSlot (g.slot p)
  pageAl : ∀ p ∈ g.pages, p.toNat % 65536 = 0
  largeGot : ∀ r ∈ g.larges, r ∈ g.taken
  chunkGot : ∀ c ∈ g.chunks, c ∈ g.taken
  pagesNodup : g.pages.Nodup
  largesNodup : (g.larges.map (·.1)).Nodup
  largeHeap : ∀ r ∈ g.larges, r.1 ≠ g.heap
  chunkHeap : ∀ c ∈ g.chunks, c.1 ≠ g.heap
  chunkLarge : ∀ c ∈ g.chunks, ∀ r ∈ g.larges, c.1 ≠ r.1
  cursor : g.heap ≠ 0 → g.left = 0 ∨
    (0 < g.left.toNat ∧ g.cur.toNat % 65536 = 0 ∧ g.left.toNat % 65536 = 0 ∧
      (∃ c ∈ g.chunks, c.1.toNat ≤ g.cur.toNat ∧ g.cur.toNat + g.left.toNat ≤ c.1.toNat + c.2.toNat) ∧
      ∀ p ∈ g.pages, p.toNat + 65536 ≤ g.cur.toNat ∨ g.cur.toNat + g.left.toNat ≤ p.toNat)
  cutOk : ∀ p ∈ g.pages, 1 ≤ g.cut p ∧ g.cut p ≤ cap (g.slot p) ∧ (g.free p).length + (g.used p).length = g.cut p
  freeBlock : ∀ p ∈ g.pages, ∀ b ∈ g.free p ++ g.used p, IsBlock g p b
  freeNodup : ∀ p ∈ g.pages, (g.free p ++ g.used p).Nodup
  queueOk : ∀ s, ∀ p ∈ g.queue s, p ∈ g.pages ∧ g.slot p = s
  queueNodup : ∀ s, (g.queue s).Nodup
  emptiesOk : ∀ p ∈ g.empties, p ∈ g.pages ∧ p ∉ g.queue (g.slot p) ∧ g.used p = [] ∧ g.free p ≠ []
  emptiesNodup : g.empties.Nodup
  rest : ∀ s, ∀ p ∈ (g.queue s).tail, g.free p ≠ [] ∧ g.cut p = cap s
  detached : ∀ p ∈ g.pages, p ∉ g.queue (g.slot p) → p ∉ g.empties → g.free p = [] ∧ g.cut p = cap (g.slot p)

structure Inv (m : Mem) (g : Ghost) (live : List (USize × USize)) : Prop where
  geo : Geo m g
  liveNodup : (live.map (·.1)).Nodup
  liveBlock : ∀ q ∈ live, (∃ p ∈ g.pages, q.1 ∈ g.used p ∧ q.2 = slotSize (g.slot p)) ∨
    (∃ r ∈ g.larges, q.1 = r.1 + hdr ∧ q.2 = r.2 - hdr)
  largeLive : ∀ r ∈ g.larges, (r.1 + hdr, r.2 - hdr) ∈ live
  cells : ∀ a v, Cell g m.root a v → m.word a = v

def Good (m : Mem) (live : List (USize × USize)) : Prop := ∃ g, Inv m g live

def InPages (m : Mem) (p n : USize) : Prop :=
  ∀ x : Nat, p.toNat ≤ x → x < p.toNat + n.toNat → ∃ r ∈ m.got, r.1.toNat ≤ x ∧ x < r.1.toNat + r.2.toNat

def Apart (p q : USize × USize) : Prop := p.1.toNat + p.2.toNat ≤ q.1.toNat ∨ q.1.toNat + q.2.toNat ≤ p.1.toNat

def SmallSize (sz : USize) : Prop := sz.toNat % 8 = 0 ∧ 8 ≤ sz.toNat ∧ sz.toNat ≤ 1024

end Hpl.Alloc
