module

public import HplRt.Mem
public import HplRt.AllocGeo
public import HplRt.Span
public import HplRt.Loop

@[expose] public section

namespace HplRt.Alloc
open HplRt.Mem

variable {m : Type → Type} [Monad m] [RawMem m]

@[specialize] def zero (p k : USize) : m UInt8 :=
  Loop.down k p (fun _ p => do let _ ← store p 0; return .next (p + 8)) fun _ => return 0

@[specialize] def carve (p step k : USize) : m UInt8 :=
  Loop.down k p (fun k p => do let _ ← store p (if k = 1 then 0 else p + step); return .next (p + step)) fun _ => return 0

@[specialize] def lock (r k : USize) : m Bool :=
  Loop.down k () (fun _ _ => do return if ← cas (r + rLock) 0 1 then .done true else .next ()) fun _ => return false

@[inline] def unlock (r : USize) : m UInt8 := do
  let _ ← cas (r + rLock) 1 0
  return 0

@[specialize] def adopt (r : USize) : m USize := do
  if (← aload (r + rOrphans)) == 0 then return 0
  if !(← lock r fuel) then return 0
  let o ← load (r + rOrphans)
  if o != 0 then
    let _ ← store (r + rOrphans) (← load (o + hNext))
  let _ ← unlock r
  return o

@[specialize] def heap : m USize := do
  let h ← tls
  let r ← root
  if h != r + rootEmpty then return h
  let o ← adopt r
  if o != 0 then
    let _ ← tlsSet o
    return o
  let pg ← Span.take pageAlign pageAlign
  if pg == 0 then return 0
  let _ ← zero pg heapWords
  let _ ← tlsSet pg
  return pg

@[specialize] def detach : m UInt8 := do
  let h ← tls
  let r ← root
  if h == r + rootEmpty then return 0
  let _ ← tlsSet (r + rootEmpty)
  if !(← lock r fuel) then return 0
  let _ ← store (h + hNext) (← load (r + rOrphans))
  let _ ← store (r + rOrphans) h
  unlock r

@[inline] def cap (size : USize) : USize := (pageAlign - hdr) / size

@[inline] def head (h s : USize) : m USize := do
  let d ← load (h + s)
  return if d == 0 then 0 else h + d

@[inline] def setHead (h s pg : USize) : m UInt8 := store (h + s) (if pg == 0 then 0 else pg - h)

@[specialize] def link (h s pg : USize) : m UInt8 := do
  let hd ← head h s
  if hd == 0 then
    let _ ← store (pg + pNext) 0
    let _ ← store (pg + pPrev) 0
    setHead h s pg
  else
    let n ← load (hd + pNext)
    let _ ← store (pg + pNext) n
    let _ ← store (pg + pPrev) hd
    let _ ← store (hd + pNext) pg
    if n != 0 then store (n + pPrev) pg else return 0

@[specialize] def unlink (pg : USize) : m UInt8 := do
  let p ← load (pg + pPrev)
  let n ← load (pg + pNext)
  let _ ← store (p + pNext) n
  if n != 0 then store (n + pPrev) p else return 0

@[specialize] def retire (h pg : USize) : m UInt8 := do
  let _ ← store (pg + pNext) (← load (h + hEmpty))
  store (h + hEmpty) pg

@[specialize] def unmake (h pg : USize) : m UInt8 := do
  let f ← load (pg + pFresh)
  let size ← load (pg + oSize)
  let made := if f == 0 then cap size else (f - (pg + hdr)) / size
  store (h + hMade) ((← load (h + hMade)) - made)

@[noinline, specialize] def settle (h pg f u : USize) : m UInt8 := do
  let s ← load (pg + oSlot)
  if (← head h s) == pg then return 0
  if f == 0 then
    if u == 0 then retire h pg else link h s pg
  else
    let _ ← unlink pg
    retire h pg

@[specialize] def freeLocal (h pg p : USize) : m UInt8 := do
  let f ← load (pg + pFree)
  let _ ← store p f
  let _ ← store (pg + pFree) p
  let u := (← load (pg + pUsed)) - 1
  let _ ← store (pg + pUsed) u
  if f == 0 || u == 0 then settle h pg f u else return 0

@[specialize] def reclaim (h p k : USize) : m UInt8 :=
  Loop.down k p (fun _ p => do
    if p == 0 then return .done 0
    let next ← load p
    let _ ← freeLocal h (pageOf p) p
    return .next next) fun _ => return 0


@[specialize] def drain (h : USize) : m UInt8 := do
  let r ← aload (h + hRemote)
  if r == 0 then return 0
  if !(← cas (h + hRemote) r 0) then return 0
  reclaim h r fuel

@[noinline, specialize] def pushRemote (a p k : USize) : m UInt8 :=
  Loop.down k () (fun _ _ => do
    let r ← aload a
    let _ ← store p r
    return if ← cas a r p then .done 0 else .next ()) fun _ => return 0

@[specialize] def takePage (h : USize) : m USize := do
  let left ← load (h + hLeft)
  if left != 0 then
    let cur ← load (h + hCur)
    let _ ← store (h + hCur) (cur + pageAlign)
    let _ ← store (h + hLeft) (left - pageAlign)
    return cur
  let c ← Span.take chunkBytes pageAlign
  if c == 0 then Span.take pageAlign pageAlign else
  let _ ← store (h + hCur) (c + pageAlign)
  let _ ← store (h + hLeft) (chunkBytes - pageAlign)
  return c

@[specialize] def cut (h pg size f : USize) : m USize := do
  let avail := (pg + pageAlign - f) / size
  let want := if size < cutBytes then cutBytes / size else 1
  let k := if avail < want then avail else want
  let _ ← store (h + hMade) ((← load (h + hMade)) + k)
  let _ ← carve (f + size) size (k - 1)
  let _ ← store (pg + pFresh) (if avail = k then 0 else f + k * size)
  let _ ← store (pg + pFree) (if k = 1 then 0 else f + size)
  return f

@[specialize] def ready (h s k : USize) : m USize :=
  Loop.down k () (fun _ _ => do
    let pg ← head h s
    if pg == 0 then return .done 0
    if (← load (pg + pFree)) != 0 || (← load (pg + pFresh)) != 0 then return .done pg
    let n ← load (pg + pNext)
    let _ ← setHead h s n
    if n != 0 then let _ ← store (n + pPrev) 0
    let _ ← store (pg + pNext) 0
    let _ ← store (pg + pUsed) (cap (← load (pg + oSize)))
    return .next ()) fun _ => return 0

@[specialize] def refill (slot size : USize) : m USize := do
  let h ← heap
  if h == 0 then return 0
  let _ ← drain h
  let pg ← ready h slot fuel
  if pg != 0 then
    let p ← load (pg + pFree)
    if p != 0 then
      let _ ← store (pg + pFree) (← load p)
      return p
    cut h pg size (← load (pg + pFresh))
  else
  let e ← load (h + hEmpty)
  if e != 0 then
    let _ ← store (h + hEmpty) (← load (e + pNext))
    let _ ← store (e + pNext) 0
    let _ ← store (e + pPrev) 0
    let _ ← setHead h slot e
    if (← load (e + oSlot)) == slot then
      let p ← load (e + pFree)
      let _ ← store (e + pFree) (← load p)
      return p
    let _ ← unmake h e
    let _ ← store (e + oSlot) slot
    let _ ← store (e + oSize) size
    let _ ← store (e + pFree) 0
    return ← cut h e size (e + hdr)
  let pg ← takePage h
  if pg == 0 then return 0
  let _ ← store (pg + oOwner) h
  let _ ← store (pg + oSlot) slot
  let _ ← store (pg + oSize) size
  let _ ← store (pg + pFree) 0
  let _ ← store (pg + pUsed) 0
  let _ ← store (pg + pNext) 0
  let _ ← store (pg + pPrev) 0
  let _ ← setHead h slot pg
  cut h pg size (pg + hdr)

@[specialize] def allocSlot (slot size : USize) : m USize := do
  let h ← tls
  let pg := h + (← load (h + slot))
  let p ← load (pg + pFree)
  if p == 0 then refill slot size else
  let _ ← store (pg + pFree) (← load p)
  return p

@[specialize] def allocSmall (sz : USize) : m USize := allocSlot sz sz

@[specialize] def addShared (a d k : USize) : m UInt8 :=
  Loop.down k () (fun _ _ => do
    let v ← aload a
    return if ← cas a v (v + d) then .done 0 else .next ()) fun _ => return 0

@[specialize] def largeNew (b : USize) : m USize := do
  let pg ← Span.take b pageAlign
  if pg == 0 then return 0
  let _ ← store (pg + oOwner) 0
  let _ ← store (pg + oSize) (b - hdr)
  let _ ← store (pg + oBytes) b
  let _ ← addShared ((← root) + rLarge) 1 fuel
  return pg + hdr

@[specialize] def allocLarge (n : USize) : m USize := do
  if n > largeMax then return 0
  largeNew (roundUp (n + hdr) pageAlign)

@[specialize] def alloc (n : USize) : m USize :=
  if n ≤ smallMax then
    let sz := if n = 0 then 8 else roundUp n 8
    allocSlot sz sz
  else if n ≤ medMax then
    let b := medSize n
    allocSlot (medSlot b) b
  else allocLarge n

@[noinline, specialize] def freeLarge (pg : USize) : m UInt8 := do
  let _ ← addShared ((← root) + rLarge) (0 - 1) fuel
  Span.give pg (← load (pg + oBytes))

@[specialize] def free (p : USize) : m UInt8 := do
  let pg := pageOf p
  let h ← tls
  let o ← load (pg + oOwner)
  if o == h then freeLocal h pg p
  else if o == 0 then freeLarge pg
  else pushRemote (o + hRemote) p fuel

@[specialize] def usable (p : USize) : m USize := load (pageOf p + oSize)

@[specialize] def length (p k acc : USize) : m USize :=
  Loop.down k (p, acc) (fun _ (p, acc) => do
    if p == 0 then return .done acc
    return .next (← load p, acc + 1)) fun (_, acc) => return acc

@[specialize] def pagesFree (pg k acc : USize) : m USize :=
  Loop.down k (pg, acc) (fun _ (pg, acc) => do
    if pg == 0 then return .done acc
    return .next (← load (pg + pNext), ← length (← load (pg + pFree)) fuel acc)) fun (_, acc) => return acc

@[specialize] def freeIn (h k acc : USize) : m USize :=
  Loop.down k acc (fun k acc => do return .next (← pagesFree (← head h (8 * k)) fuel acc)) fun acc => do
    pagesFree (← load (h + hEmpty)) fuel acc

@[specialize] def liveFrom (h k acc : USize) : m USize :=
  Loop.down k (h, acc) (fun _ (h, acc) => do
    if h == 0 then return .done acc
    let free ← freeIn h (slotMax / 8) (← length (← aload (h + hRemote)) fuel 0)
    return .next (← load (h + hNext), acc + (← load (h + hMade)) - free)) fun (_, acc) => return acc

@[specialize] def live : m USize := do
  let h ← tls
  let r ← root
  let n ← aload (r + rLarge)
  let n ← liveFrom (← aload (r + rOrphans)) fuel n
  if h == r + rootEmpty then return n
  liveFrom h 1 n

def allocSmallIO (sz : USize) : BaseIO USize := allocSmall sz
def allocIO (n : USize) : BaseIO USize := alloc n
def freeIO (p : USize) : BaseIO UInt8 := free p
def usableIO (p : USize) : BaseIO USize := usable p
def detachIO : BaseIO UInt8 := detach
def liveIO : BaseIO USize := live

end HplRt.Alloc