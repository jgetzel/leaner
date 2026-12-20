module

public import HplRt.Mem
public import HplRt.AllocGeo
public import HplRt.Loop

@[expose] public section

namespace HplRt.Span
open HplRt.Mem HplRt.Alloc

@[inline] def rHead : USize := 4064
@[inline] def rLock : USize := 4072
@[inline] def rDirty : USize := 4080
@[inline] def rClean : USize := 4088
@[inline] def sNext : USize := 0
@[inline] def sSize : USize := 8
@[inline] def reserveBytes : USize := 67108864
@[inline] def dirtyMax : USize := 67108864

variable {m : Type → Type} [Monad m] [RawMem m]

@[specialize] def lock (r k : USize) : m Bool :=
  Loop.down k () (fun _ _ => do return if ← cas (r + rLock) 0 1 then .done true else .next ()) fun _ => return false

@[inline] def unlock (r : USize) : m UInt8 := do
  let _ ← cas (r + rLock) 1 0
  return 0

@[inline] def fits (s z n al : USize) : Bool :=
  let a := roundUp s al
  s ≤ a && a - s ≤ z && n ≤ z - (a - s)

@[specialize] def find (l n al k : USize) : m USize :=
  Loop.down k l (fun _ l => do
    let s ← load l
    if s == 0 then return .done 0
    if fits s (← load (s + sSize)) n al then return .done l
    return .next (s + sNext)) fun _ => return 0

@[specialize] def link (l a z : USize) : m USize := do
  if z == 0 then return l
  let _ ← store (a + sNext) (← load l)
  let _ ← store (a + sSize) z
  let _ ← store l a
  return a + sNext

@[specialize] def cut (r l n al : USize) (dirty : Bool) : m USize := do
  let s ← load l
  let z ← load (s + sSize)
  let a := roundUp s al
  let _ ← store l (← load (s + sNext))
  let l2 ← link l s (a - s)
  let _ ← link l2 (a + n) (s + z - (a + n))
  if dirty then
    let d ← load (r + rDirty)
    let _ ← store (r + rDirty) (if n ≤ d then d - n else 0)
  return a

@[specialize] def after (l a k : USize) : m USize :=
  Loop.down k l (fun _ l => do
    let s ← load l
    return if s == 0 || a ≤ s then .done l else .next (s + sNext)) fun _ => return 0

@[inline] def head64 (n : USize) : USize := if pageAlign < n then pageAlign else n

@[specialize] def insert (h a n : USize) (clean : Bool) : m UInt8 := do
  if n == 0 then return 0
  let l ← after h a fuel
  if l == 0 then return 0
  let nx ← load l
  let joinNext := nx != 0 && a + n == nx
  let nn ← if joinNext then load (nx + sNext) else pure nx
  let nz ← if joinNext then (return n + (← load (nx + sSize))) else pure n
  if clean && joinNext then let _ ← purge nx (head64 (nz - n))
  let lz ← if l != h then load (l + sSize) else pure 0
  if l != h && l + lz == a then
    if clean then let _ ← purge a (head64 n)
    let _ ← store (l + sSize) (lz + nz)
    store (l + sNext) nn
  else
    let _ ← store (a + sNext) nn
    let _ ← store (a + sSize) nz
    store l a

@[specialize] def put (r a n : USize) : m UInt8 := do
  let d ← load (r + rDirty)
  if dirtyMax < n || dirtyMax - n < d then
    if pageAlign < n then let _ ← purge (a + pageAlign) (n - pageAlign)
    insert (r + rClean) a n true
  else
    let _ ← store (r + rDirty) (d + n)
    insert (r + rHead) a n false

@[specialize] def grow (r n al : USize) : m USize := do
  let want := n + (al - pageAlign)
  let big := if want < reserveBytes then reserveBytes else want
  let p ← pages big
  let (p, b) ← if p != 0 || big == want then pure (p, big) else do
    let q ← pages want
    pure (q, want)
  if p == 0 then return 0
  let a := roundUp p al
  let _ ← insert (r + rClean) p (a - p) true
  let _ ← insert (r + rClean) (a + n) (p + b - (a + n)) true
  return a

@[noinline, specialize] def take (n al : USize) : m USize := do
  let r ← root
  if !(← lock r fuel) then return 0
  let l ← find (r + rHead) n al fuel
  let a ← if l != 0 then cut r l n al true else do
    let c ← find (r + rClean) n al fuel
    if c != 0 then cut r c n al false else grow r n al
  let _ ← unlock r
  return a

@[noinline, specialize] def give (a n : USize) : m UInt8 := do
  let r ← root
  if !(← lock r fuel) then return 0
  let _ ← put r a n
  unlock r

def takeIO (n al : USize) : BaseIO USize := take n al
def giveIO (a n : USize) : BaseIO UInt8 := give a n

end HplRt.Span
