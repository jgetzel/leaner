import HplRt.Alloc
import Std.Data.HashSet
open HplRt.Mem HplRt.Alloc

def bump (_ : Nat) (got : List Region) (n : USize) : USize :=
  let a := got.foldl (fun a r => max a (r.1.toNat + r.2.toNat)) 1048576
  if a + n.toNat ≥ USize.size then 0 else USize.ofNat a

def start : Mem := { bytes := fun _ => 0, got := [], asked := 0, src := bump, junk := fun _ _ => 0, tls := 4096 + rootEmpty, root := 4096 }

def coveredBy (L : List Region) (p n : USize) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | k + 1, cur =>
      if cur ≥ p.toNat + n.toNat then true else
      match L.find? (fun r => r.1.toNat ≤ cur && cur < r.1.toNat + r.2.toNat) with
      | some r => go k (r.1.toNat + r.2.toNat)
      | none => false
  go (L.length + 1) p.toNat

def spansOf (m : Mem) : List Region :=
  let rec go : Nat → USize → List Region → List Region
    | 0, _, acc => acc.reverse
    | k + 1, s, acc => if s == 0 then acc.reverse else go k (m.word s) ((s, m.word (s + 8)) :: acc)
  go 100000 (m.word (m.root + 4064)) []

def sizes : Array USize := #[512, 1000, 1024, 1025, 2048, 5000, 16384, 16385, 20000, 70000, 4096, 4097, 300000]

def bad (m : Mem) (live : List (USize × USize)) (n p : USize) : Option String :=
  let u := ((usable p : M USize) m).1
  if p == 0 then some "no memory"
  else if p % 8 != 0 then some "not aligned"
  else if u < n then some s!"usable {u} below the {n} asked"
  else if !(coveredBy m.got p u) then some "not in a region held"
  else if live.any fun q => !(p + u ≤ q.1 || q.1 + q.2 ≤ p) then some "shares a byte with a live block"
  else none

def freeChecked (m : Mem) (p : USize) : Except String Mem := do
  let pg := pageOf p
  let large := m.word (pg + oOwner) == 0 && pg + hdr == p
  let b := m.word (pg + oBytes)
  let m' := ((free p : M UInt8) m).2
  if large && !coveredBy (spansOf m') pg b then
    throw "a large block's region is not back in the pool after its free"
  return m'

def run (steps : Nat) : Except String (Nat × Mem) := do
  let mut m := start
  let mut live : List (USize × USize) := []
  let mut seed : Nat := 12345
  let mut allocs := 0
  for sz in [512, 768, 1016, 1024] do
    let (p, m') := (allocSmall sz : M USize) m
    m := m'
    if let some e := bad m live sz p then throw s!"allocSmall {sz}: {e}"
    if ((usable p : M USize) m).1 != sz then throw s!"allocSmall {sz}: usable is not {sz}"
    live := (p, sz) :: live
    allocs := allocs + 1
  for _ in [0:steps] do
    seed := (seed * 1103515245 + 12345) % 2147483648
    let r := seed / 65536
    if r % 3 != 0 || live.isEmpty then
      let n := sizes[r / 3 % sizes.size]!
      let (p, m') := (alloc n : M USize) m
      m := m'
      if let some e := bad m live n p then throw s!"alloc {n} at step {allocs}: {e}"
      live := (p, ((usable p : M USize) m).1) :: live
      allocs := allocs + 1
    else
      let q := live[r / 3 % live.length]!
      m ← freeChecked m q.1
      live := live.erase q
  let k := ((HplRt.Alloc.live : M USize) m).1
  if k.toNat != live.length then throw s!"live says {k}, {live.length} blocks are live"
  for q in live do
    m ← freeChecked m q.1
  if ((HplRt.Alloc.live : M USize) m).1 != 0 then throw "blocks left after every free"
  for n in [300000, 70000, 20000] do
    let (p, m') := (alloc n : M USize) m
    if p == 0 then throw s!"alloc {n} after every free: no memory"
    if m'.got.length != m.got.length then throw s!"a request of {n} bytes after every free took a new region"
    m ← freeChecked m' p
  let (p, m1) := (alloc 5000000 : M USize) m
  if p == 0 then throw "alloc 5000000: no memory"
  m ← freeChecked m1 p
  let mut ps : List USize := []
  for _ in [0:9] do
    let (p, m') := (alloc (4194304 - hdr) : M USize) m
    if p == 0 then throw "alloc 4 MiB - hdr: no memory"
    m := m'
    ps := p :: ps
  for p in ps do
    m ← freeChecked m p
  let pooled := (ps.filter fun p => coveredBy (spansOf m) (pageOf p) 4194304).length
  if pooled != 9 then throw s!"{pooled} of nine 4 MiB regions back in the pool after their frees, not 9"
  return (allocs, m)

def reuse : Except String Mem := do
  let mut m := start
  let mut ps : List USize := []
  for _ in [0:6] do
    let (p, m') := (alloc 16384 : M USize) m
    if p == 0 then throw "alloc 16384: no memory"
    m := m'
    ps := ps ++ [p]
  let pa := pageOf ps[0]!
  if (ps.take 3).any (fun p => pageOf p != pa) then throw "the first three 16384-byte blocks are not on one page"
  for p in ps.take 3 do
    m ← freeChecked m p
  let h := m.tls
  let (q, m') := (alloc 1000 : M USize) m
  if q == 0 then throw "alloc 1000 after a page emptied: no memory"
  if pageOf q != pa then throw "alloc 1000 did not take the page its class left empty"
  if m'.word (h + hCur) != m.word (h + hCur) || m'.word (h + hLeft) != m.word (h + hLeft) || m'.got.length != m.got.length then
    throw "alloc 1000 took a new page while an empty page was held"
  m := m'
  for p in q :: ps.drop 3 do
    m ← freeChecked m p
  if ((HplRt.Alloc.live : M USize) m).1 != 0 then throw "blocks left after the reuse run"
  return m


structure TMem where
  m : Mem
  dirty : Std.HashSet Nat

abbrev TM := StateM TMem

def pgOf (a : USize) : Nat := a.toNat / 4096

def TMem.wrote (s : TMem) (a : USize) : Std.HashSet Nat := (s.dirty.insert (pgOf a)).insert (pgOf (a + 7))

instance : RawMem TM where
  load a := return (← get).m.word a
  store a v := do modify fun s => ({ m := s.m.setWord a v, dirty := s.wrote a } : TMem); return 0
  aload a := return (← get).m.word a
  cas a e n := do
    let s ← get
    if s.m.word a = e then
      set ({ m := s.m.setWord a n, dirty := s.wrote a } : TMem)
      return true
    else return false
  pages n := do
    let s ← get
    let (p, m') := (pages n : M USize) s.m
    set ({ s with m := m' } : TMem)
    return p
  purge a n := do
    let s ← get
    let (_, m') := (purge a n : M UInt8) s.m
    let lo := (a.toNat + 4095) / 4096
    let hi := (a.toNat + n.toNat) / 4096
    set ({ m := m', dirty := (List.range (hi - lo)).foldl (fun d i => d.erase (lo + i)) s.dirty } : TMem)
    return 0
  tls := return (← get).m.tls
  tlsSet h := do modify fun s => ({ s with m := { s.m with tls := h } } : TMem); return 0
  root := return (← get).m.root

def touch (s : TMem) (p n : USize) : TMem :=
  { s with dirty := (List.range ((p.toNat + n.toNat + 4095) / 4096 - p.toNat / 4096)).foldl (fun d i => d.insert (p.toNat / 4096 + i)) s.dirty }

def spansAt (m : Mem) (off : USize) : List Region :=
  let rec go : Nat → USize → List Region → List Region
    | 0, _, acc => acc.reverse
    | k + 1, s, acc => if s == 0 then acc.reverse else go k (m.word s) ((s, m.word (s + 8)) :: acc)
  go 100000 (m.word (m.root + off)) []

def dirtyIn (s : TMem) (p n : Nat) : Nat :=
  ((List.range ((p + n + 4095) / 4096 - p / 4096)).filter fun i => s.dirty.contains (p / 4096 + i)).length * 4096

def checkDirty (s : TMem) (at_ : String) : Except String Unit := do
  let D := spansAt s.m 4064
  let C := spansAt s.m 4088
  let free := (D ++ C).foldl (fun a r => a + dirtyIn s r.1.toNat r.2.toNat) 0
  if free > HplRt.Span.dirtyMax.toNat + 65536 * C.length then
    throw s!"{at_}: {free} dirty free bytes, above dirtyMax {HplRt.Span.dirtyMax.toNat} + 64 KiB for each of {C.length} clean spans"
  let rd := (s.m.word (s.m.root + 4080)).toNat
  let total := (D.map (·.2.toNat)).foldl (· + ·) 0
  if rd != total then throw s!"{at_}: the dirty count reads {rd}, the dirty spans hold {total} bytes"
  if rd > HplRt.Span.dirtyMax.toNat then throw s!"{at_}: the dirty count {rd} is above dirtyMax"
  for c in C do
    if c.2.toNat > 65536 && dirtyIn s (c.1.toNat + 65536) (c.2.toNat - 65536) > 0 then
      throw s!"{at_}: clean span at {c.1} of {c.2} bytes has dirty pages past its first 64 KiB"

def tstart : TMem := { m := start, dirty := {} }

def tstep {α : Type} (x : TM α) (s : TMem) : α × TMem := x.run s

def regrow : Except String Unit := do
  let big : USize := 67108864
  let mut s := tstart
  let (a, s1) := tstep (HplRt.Span.take big pageAlign) s
  let (b, s2) := tstep (HplRt.Span.take big pageAlign) s1
  if a == 0 || b == 0 then throw "Span.take 64 MiB: no memory"
  s := touch (touch s2 a big) b big
  s := (tstep (HplRt.Span.give b big) s).2
  checkDirty s "give b"
  s := (tstep (HplRt.Span.give a big) s).2
  checkDirty s "give a"
  let (x, s3) := tstep (HplRt.Span.take big pageAlign) s
  if x == 0 then throw "Span.take 64 MiB again: no memory"
  s := touch s3 x big
  s := (tstep (HplRt.Span.give x big) s).2
  checkDirty s "give x"
  for i in [0:6] do
    let (y, s4) := tstep (HplRt.Span.take big pageAlign) s
    if y == 0 then throw "Span.take 64 MiB in a cycle: no memory"
    s := (tstep (HplRt.Span.give y big) (touch s4 y big)).2
    checkDirty s s!"cycle {i}"

def budget : Except String Nat := do
  let mut s := tstart
  let n : USize := 4194304 - hdr
  let (p, s1) := tstep (alloc 524288 : TM USize) s
  if p == 0 then throw "alloc 512 KiB: no memory"
  s := touch s1 p 524288
  s := (tstep (free p : TM UInt8) s).2
  let asked := s.m.asked
  let got := s.m.got.length
  for _ in [0:4] do
    let (q, s2) := tstep (alloc 524288 : TM USize) s
    if q == 0 then throw "alloc 512 KiB again: no memory"
    s := (tstep (free q : TM UInt8) (touch s2 q 524288)).2
  if s.m.asked != asked || s.m.got.length != got then throw "a 512 KiB block freed and taken again under the budget was purged or took a new region"
  checkDirty s "churn"
  let mut ps : List USize := []
  for _ in [0:20] do
    let (q, s2) := tstep (alloc n : TM USize) s
    if q == 0 then throw "alloc 4 MiB - hdr: no memory"
    s := touch s2 (pageOf q) 4194304
    ps := ps ++ [q]
  for q in ps do
    s := (tstep (free q : TM UInt8) s).2
    checkDirty s s!"free of the 4 MiB block at {q}"
  let rd := (s.m.word (s.m.root + 4080)).toNat
  if rd + 4194304 ≤ HplRt.Span.dirtyMax.toNat then throw s!"after twenty 4 MiB frees the dirty count is {rd}, and a fourth of them would still fit the budget"
  let C := spansAt s.m 4088
  let D := spansAt s.m 4064
  let back := (ps.filter fun q => coveredBy C (pageOf q + 65536) (4194304 - 65536)).length
  let kept := (ps.filter fun q => coveredBy D (pageOf q) 4194304).length
  if back == 0 || back + kept != 20 then throw s!"of the twenty 4 MiB regions {kept} are in dirty spans and {back} were purged into clean spans past the budget"
  for q in ps do
    if dirtyIn s (pageOf q).toNat 4194304 > 0 && coveredBy C (pageOf q) 4194304 && dirtyIn s ((pageOf q).toNat + 65536) (4194304 - 65536) > 0 then
      throw s!"the 4 MiB region at {pageOf q} is in a clean span but dirty past its first 64 KiB"
  return 20

def main : IO UInt32 := do
  match run 90, reuse, regrow, budget with
  | .ok (n, m), .ok _, .ok _, .ok k => IO.println s!"ok: {n} allocations over the model, {m.got.length} regions held at the end; an emptied page served another class; dirty free memory stays within dirtyMax plus 64 KiB per clean span over {k} 4 MiB frees that cross the budget and a 64 MiB regrow cycle"; return 0
  | .error e, _, _, _ => IO.eprintln s!"FAIL: {e}"; return 1
  | _, .error e, _, _ => IO.eprintln s!"FAIL: {e}"; return 1
  | _, _, .error e, _ => IO.eprintln s!"FAIL: {e}"; return 1
  | _, _, _, .error e => IO.eprintln s!"FAIL: {e}"; return 1
