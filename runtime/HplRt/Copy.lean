module

public import HplRt.Mem
public import HplRt.Layout
public import HplRt.Loop
public import HplRt.String

@[expose] public section

namespace HplRt.Copy
open HplRt.Layout
open HplRt.Mem (ioLoad8 ioLoad64 ioStore8 ioLoadW ioStoreW ioCopy ioEq ioCmp ioObjAlloc ioObjFree ioInc ioDecRef ioOverflow)

@[inline] def exclusive (o : USize) : BaseIO Bool := do return (← ioLoadW o 0) &&& 0xFFFFFFFF == 1

@[inline] def markOf (o : USize) : BaseIO UInt8 := do return (← ioLoad8 o Hdr.other) &&& Hdr.linMark

@[extern "hpl_mem_env_present"] opaque envPresent (name : @& String) : BaseIO Bool

set_option compiler.extract_closed false in
@[noinline] def checkMarked (o : USize) : BaseIO USize := do
  unless ← envPresent "LEAN_ABORT_ON_NONLINEAR" do return 0
  let tag ← ioLoad8 o Hdr.tag
  if tag == Tag.array then return ← Mem.ioPanic "array marked by `Array.markLinear` was used non-linearly"
  if tag == Tag.sarray then return ← Mem.ioPanic "scalar array marked by `markLinear` was used non-linearly"
  Mem.ioPanic "string marked by `String.markLinear` was used non-linearly"

@[inline] def checkNonlinear (o : USize) : BaseIO USize := do
  if (← markOf o) != 0 then checkMarked o else return 0

@[inline] def header (r : USize) (tag other : UInt8) : BaseIO UInt8 := do
  let _ ← ioStoreW r 0 1
  let _ ← ioStore8 r Hdr.other other
  ioStore8 r Hdr.tag tag

def copyString (s cap : USize) : BaseIO USize := do
  if cap > wordMax - Str.chars then
    let _ ← ioOverflow
  let sz ← ioLoadW s Buf.size
  let r ← ioObjAlloc (Str.chars + cap)
  let _ ← header r Tag.string (← markOf s)
  let _ ← ioStoreW r Buf.size sz
  let _ ← ioStoreW r Buf.cap cap
  let _ ← ioStoreW r Str.len (← ioLoadW s Str.len)
  let _ ← ioCopy (r + Str.chars) (s + Str.chars) sz
  let _ ← ioDecRef s
  return r

def copyStringNl (s cap : USize) : BaseIO USize := do
  let _ ← checkNonlinear s
  copyString s cap

def sarrayWithCap (a cap : USize) : BaseIO USize := do
  let other ← ioLoad8 a Hdr.other
  let es := (other &&& 0x7F).toUSize
  if es != 0 && cap > (wordMax - Buf.data) / es then
    let _ ← ioOverflow
  let sz ← ioLoadW a Buf.size
  let r ← ioObjAlloc (Buf.data + es * cap)
  let _ ← header r Tag.sarray other
  let _ ← ioStoreW r Buf.size sz
  let _ ← ioStoreW r Buf.cap cap
  let _ ← ioCopy (r + Buf.data) (a + Buf.data) (es * sz)
  return r

def copySArray (a cap : USize) : BaseIO USize := do
  let r ← sarrayWithCap a cap
  let _ ← ioDecRef a
  return r

def copySArrayNl (a cap : USize) : BaseIO USize := do
  let _ ← checkNonlinear a
  copySArray a cap

def copyShared (r a n : USize) : BaseIO UInt8 :=
  Loop.up 0 n () (fun i _ => do
    let x ← ioLoadW a (Buf.data + w * i)
    let _ ← ioStoreW r (Buf.data + w * i) x
    let _ ← ioInc x
    return .next ()) fun _ => return 0

def copyExpandArray (a : USize) (expand : Bool) : BaseIO USize := do
  let sz ← ioLoadW a Buf.size
  let cap0 ← ioLoadW a Buf.cap
  let cap := if expand then (cap0 + 1) * 2 else cap0
  if cap > (wordMax - Buf.data) / w then
    let _ ← ioOverflow
  let r ← ioObjAlloc (Buf.data + w * cap)
  let _ ← header r Tag.array (← markOf a)
  let _ ← ioStoreW r Buf.size sz
  let _ ← ioStoreW r Buf.cap cap
  if ← exclusive a then
    let _ ← ioCopy (r + Buf.data) (a + Buf.data) (w * sz)
    let _ ← ioObjFree a
  else
    let _ ← copyShared r a sz
    let _ ← ioDecRef a
  return r

def copyExpandArrayNl (a : USize) (expand : Bool) : BaseIO USize := do
  let _ ← checkNonlinear a
  copyExpandArray a expand

def arrayPush (a v : USize) : BaseIO USize := do
  let sz ← ioLoadW a Buf.size
  let cap ← ioLoadW a Buf.cap
  let r ← if ← exclusive a then (if cap > sz then pure a else copyExpandArray a true)
    else copyExpandArrayNl a (cap < 2 * sz + 1)
  let n ← ioLoadW r Buf.size
  let _ ← ioStoreW r (Buf.data + w * n) v
  let _ ← ioStoreW r Buf.size (n + 1)
  return r

def byteArrayPush (a : USize) (b : UInt8) : BaseIO USize := do
  let sz ← ioLoadW a Buf.size
  let cap ← ioLoadW a Buf.cap
  let next := max cap (2 * sz + 1)
  let r ← if ← exclusive a then (if cap > sz then pure a else copySArray a next)
    else copySArrayNl a next
  let _ ← ioStore8 r (Buf.data + sz) b
  let _ ← ioStoreW r Buf.size (sz + 1)
  return r

@[inline] def natArg (x : USize) : BaseIO USize := do
  if x &&& 1 == 1 then return x >>> 1
  let _ ← ioDecRef x
  return wordMax

def byteArrayCopySlice (src so dest d len : USize) (exact : UInt8) : BaseIO USize := do
  let so ← natArg so
  let d ← natArg d
  let len ← natArg len
  let ssz ← ioLoadW src Buf.size
  if so > ssz then return dest
  let dsz ← ioLoadW dest Buf.size
  let l := min len (ssz - so)
  let d := min d dsz
  let e := d + l
  let cap ← ioLoadW dest Buf.cap
  let unique ← exclusive dest
  unless unique do let _ ← checkNonlinear dest
  let r ← if unique && e ≤ cap then pure dest
    else sarrayWithCap dest (if e ≤ cap then cap else if exact != 0 then e else 2 * e)
  let _ ← ioCopy (r + Buf.data + d) (src + Buf.data + so) l
  if e > dsz then
    let _ ← ioStoreW r Buf.size e
  if r != dest then
    let _ ← ioDecRef dest
  return r

def sarrayEqCold (a b : USize) : BaseIO UInt8 := do
  let es := ((← ioLoad8 a Hdr.other) &&& 0x7F).toUSize
  return if ← ioEq (a + Buf.data) (b + Buf.data) (es * (← ioLoadW a Buf.size)) then 1 else 0

def strlenFrom (s i k : USize) : BaseIO USize :=
  Loop.down k i (fun _ i => do return if (← ioLoad8 s i) == 0 then .done i else .next (i + 1)) pure

def utf8One (s n p : USize) : BaseIO USize := do
  let c := (← ioLoad8 s p).toUSize
  let cont (k : USize) : BaseIO USize := do return (← ioLoad8 s (p + k)).toUSize
  if c &&& 0x80 == 0 then return 1
  else if c &&& 0xE0 == 0xC0 then
    if p + 1 ≥ n then return 0
    let c1 ← cont 1
    if c1 &&& 0xC0 != 0x80 then return 0
    let r := ((c &&& 0x1F) <<< 6) ||| (c1 &&& 0x3F)
    return if r < 0x80 then 0 else 2
  else if c &&& 0xF0 == 0xE0 then
    if p + 2 ≥ n then return 0
    let c1 ← cont 1
    let c2 ← cont 2
    if c1 &&& 0xC0 != 0x80 || c2 &&& 0xC0 != 0x80 then return 0
    let r := ((c &&& 0x0F) <<< 12) ||| ((c1 &&& 0x3F) <<< 6) ||| (c2 &&& 0x3F)
    return if r < 0x800 || (r ≥ 0xD800 && r ≤ 0xDFFF) then 0 else 3
  else if c &&& 0xF8 == 0xF0 then
    if p + 3 ≥ n then return 0
    let c1 ← cont 1
    let c2 ← cont 2
    let c3 ← cont 3
    if c1 &&& 0xC0 != 0x80 || c2 &&& 0xC0 != 0x80 || c3 &&& 0xC0 != 0x80 then return 0
    let r := ((c &&& 0x07) <<< 18) ||| ((c1 &&& 0x3F) <<< 12) ||| ((c2 &&& 0x3F) <<< 6) ||| (c3 &&& 0x3F)
    return if r < 0x10000 || r > 0x10FFFF then 0 else 4
  else return 0

def skipCont (s n p k : USize) : BaseIO USize :=
  Loop.down k p (fun _ p => do
    if p ≥ n then return .done p
    return if (← ioLoad8 s p) &&& 0xC0 != 0x80 then .done p else .next (p + 1)) pure

@[inline] def ascii8 (s p n : USize) : BaseIO Bool := do
  if (s + p) &&& 7 == 0 && n - p ≥ 8 then return (← ioLoad64 s p) &&& 0x8080808080808080 == 0
  return false

def validate (s n p len k : USize) : BaseIO (USize × USize) :=
  Loop.down k (p, len) (fun _ (p, len) => do
    if p ≥ n then return .done (p, len)
    if ← ascii8 s p n then return .next (p + 8, len + 8)
    let w ← utf8One s n p
    return if w == 0 then .done (p, len) else .next (p + w, len + 1)) pure

def measure (s n p out len bad k : USize) : BaseIO (USize × USize × USize) :=
  Loop.down k (p, out, len, bad) (fun _ (p, out, len, bad) => do
    if p ≥ n then return .done (out, len, bad)
    let w ← utf8One s n p
    if w != 0 then return .next (p + w, out + w, len + 1, bad)
    return .next (← skipCont s n (p + 1) wordMax, out + 3, len + 1, bad + 1)) fun (_, r) => return r

def repair (s n p d k : USize) : BaseIO UInt8 :=
  Loop.down k (p, d) (fun _ (p, d) => do
    if p ≥ n then return .done 0
    let w ← utf8One s n p
    if w != 0 then
      let _ ← ioCopy d (s + p) w
      return .next (p + w, d + w)
    let _ ← ioStore8 d 0 0xEF
    let _ ← ioStore8 d 1 0xBF
    let _ ← ioStore8 d 2 0xBD
    return .next (← skipCont s n (p + 1) wordMax, d + 3)) fun _ => return 0

def allocString (sz len : USize) : BaseIO USize := do
  if sz ≥ wordMax - Str.chars then
    let _ ← ioOverflow
  let r ← ioObjAlloc (Str.chars + sz + 1)
  let _ ← header r Tag.string 0
  let _ ← ioStoreW r Buf.size (sz + 1)
  let _ ← ioStoreW r Buf.cap (sz + 1)
  let _ ← ioStoreW r Str.len len
  let _ ← ioStore8 r (Str.chars + sz) 0
  return r

def allocBytes (n : USize) : BaseIO USize := do
  if n > wordMax - Buf.data then
    let _ ← ioOverflow
  let r ← ioObjAlloc (Buf.data + n)
  let _ ← header r Tag.sarray 1
  let _ ← ioStoreW r Buf.size n
  let _ ← ioStoreW r Buf.cap n
  return r

def mkStringFrom (s n : USize) : BaseIO USize := do
  let (q, len0) ← validate s n 0 0 wordMax
  let (out, len, bad) ← if q == n then pure (n, len0, 0) else measure s n q q len0 0 wordMax
  let r ← allocString out len
  if bad == 0 then
    let _ ← ioCopy (r + Str.chars) s n
  else
    let _ ← ioCopy (r + Str.chars) s q
    let _ ← repair s n q (r + Str.chars + q) wordMax
  return r

def mkString (s : USize) : BaseIO USize := do
  mkStringFrom s (← strlenFrom s 0 wordMax)

def mkStringUnchecked (s sz len : USize) : BaseIO USize := do
  let r ← allocString sz len
  let _ ← ioCopy (r + Str.chars) s sz
  return r

@[inline] def writeUtf8 (d : USize) (c : UInt32) (w : USize) : BaseIO UInt8 := do
  if w == 1 then
    ioStore8 d 0 c.toUInt8
  else if w == 2 then
    let _ ← ioStore8 d 0 ((c >>> 6) ||| 0xC0).toUInt8
    ioStore8 d 1 ((c &&& 0x3F) ||| 0x80).toUInt8
  else if w == 3 then
    let _ ← ioStore8 d 0 ((c >>> 12) ||| 0xE0).toUInt8
    let _ ← ioStore8 d 1 (((c >>> 6) &&& 0x3F) ||| 0x80).toUInt8
    ioStore8 d 2 ((c &&& 0x3F) ||| 0x80).toUInt8
  else
    let _ ← ioStore8 d 0 (((c >>> 18) &&& 0x07) ||| 0xF0).toUInt8
    let _ ← ioStore8 d 1 (((c >>> 12) &&& 0x3F) ||| 0x80).toUInt8
    let _ ← ioStore8 d 2 (((c >>> 6) &&& 0x3F) ||| 0x80).toUInt8
    ioStore8 d 3 ((c &&& 0x3F) ||| 0x80).toUInt8

def stringUtf8Set (s p : USize) (c : UInt32) : BaseIO USize := do
  if p &&& 1 == 0 then return s
  let i := p >>> 1
  let n := (← ioLoadW s Buf.size) - 1
  let src := s + Str.chars
  String.setAt s n i c (fun _ => ioLoad8 src i) fun _ e w out => do
    let unique ← exclusive s
    if n == out && unique then
      let _ ← writeUtf8 (src + i) c w
      return s
    unless unique do let _ ← checkNonlinear s
    let r ← allocString out (← ioLoadW s Str.len)
    let _ ← ioStore8 r Hdr.other (← markOf s)
    let dst := r + Str.chars
    let _ ← ioCopy dst src i
    let _ ← writeUtf8 (dst + i) c w
    let _ ← ioCopy (dst + i + w) (src + e) (n - e)
    let _ ← ioDecRef s
    return r

@[inline] def pushAt (s sz : USize) (c : UInt32) : BaseIO USize := do
  let d := s + Str.chars + sz - 1
  let n := String.charWidth c
  let _ ← writeUtf8 d c n
  let _ ← ioStore8 d n 0
  let _ ← ioStoreW s Buf.size (sz + n)
  let _ ← ioStoreW s Str.len ((← ioLoadW s Str.len) + 1)
  return s

def pushCold (s : USize) (c : UInt32) : BaseIO USize := do
  let sz ← ioLoadW s Buf.size
  let next := 2 * (sz + 5)
  let r ← if ← exclusive s then (if (← ioLoadW s Buf.cap) ≥ sz + 4 then pure s else copyString s next)
    else copyStringNl s next
  pushAt r sz c

@[inline] def charAt (a i : USize) : BaseIO UInt32 := do
  let x ← ioLoadW a (Buf.data + w * i)
  if w == 8 then return (x >>> 1).toUInt32 else Mem.ioLoad32 .st x Ctor.fields

def ofCharArray (a : USize) : BaseIO USize := do
  let n ← ioLoadW a Buf.size
  let sz ← Loop.up 0 n (0 : USize) (fun i sz => do return .next (sz + String.charWidth (← charAt a i))) pure
  let r ← allocString sz n
  Loop.up 0 n (r + Str.chars) (fun i d => do
    let c ← charAt a i
    let k := String.charWidth c
    let _ ← writeUtf8 d c k
    return .next (d + k)) fun _ => return r

@[inline] def contCount (w : UInt64) : UInt64 :=
  let lo : UInt64 := 0x0101010101010101
  let c : UInt64 := ((w &&& ~~~(w <<< (1 : UInt64))) >>> (7 : UInt64)) &&& lo
  (c * lo) >>> (56 : UInt64)

def contRange (p b e : USize) (c : UInt64) : BaseIO UInt64 :=
  Loop.up b e c (fun i c => do return .next (if (← ioLoad8 p i) &&& 0xC0 == 0x80 then c + 1 else c)) pure

def utf8Length (p n : USize) : BaseIO USize := do
  let a := min n ((0 - p) &&& 7)
  let k := (n - a) / 8
  let c ← contRange p 0 a 0
  let c ← Loop.up 0 k c (fun j c => do return .next (c + contCount (← ioLoad64 p (a + 8 * j)))) pure
  let c ← contRange p (a + 8 * k) n c
  return n - c.toUSize

def mkStringFromBytes (s n : USize) : BaseIO USize := mkStringFrom s n

def mkStringFromBytesUnchecked (s n : USize) : BaseIO USize := do mkStringUnchecked s n (← utf8Length s n)

def mkAsciiStringUnchecked (s : USize) : BaseIO USize := do
  let n ← strlenFrom s 0 wordMax
  mkStringUnchecked s n n

@[inline] def cont8 (s i : USize) : BaseIO UInt32 := do return (← ioLoad8 s i).toUInt32 &&& 0x3F

def getFastCold (s i n : USize) (c : UInt8) : BaseIO UInt32 := do
  let c := c.toUInt32
  if c &&& 0xE0 == 0xC0 && i + 1 < n then
    let r := ((c &&& 0x1F) <<< 6) ||| (← cont8 s (i + 1))
    if r ≥ 0x80 then return r
  if c &&& 0xF0 == 0xE0 && i + 2 < n then
    let r := ((c &&& 0x0F) <<< 12) ||| ((← cont8 s (i + 1)) <<< 6) ||| (← cont8 s (i + 2))
    if r ≥ 0x800 && (r < 0xD800 || r > 0xDFFF) then return r
  if c &&& 0xF8 == 0xF0 && i + 3 < n then
    let r := ((c &&& 0x07) <<< 18) ||| ((← cont8 s (i + 1)) <<< 12) ||| ((← cont8 s (i + 2)) <<< 6) ||| (← cont8 s (i + 3))
    if r ≥ 0x10000 && r ≤ 0x10FFFF then return r
  return 65

def utf8Get (s p : USize) : BaseIO UInt32 := do
  if p &&& 1 == 0 then return 65
  let i := p >>> 1
  let n := (← ioLoadW s Buf.size) - 1
  if i ≥ n then return 65
  let c ← ioLoad8 (s + Str.chars) i
  if c &&& 0x80 == 0 then return c.toUInt32
  getFastCold (s + Str.chars) i n c

def toUtf8 (s : USize) : BaseIO USize := do
  let n := (← ioLoadW s Buf.size) - 1
  let r ← allocBytes n
  let _ ← ioCopy (r + Buf.data) (s + Str.chars) n
  let _ ← ioDecRef s
  return r

def fromUtf8 (a : USize) : BaseIO USize := do
  let n ← ioLoadW a Buf.size
  let r ← allocString n (← utf8Length (a + Buf.data) n)
  let _ ← ioCopy (r + Str.chars) (a + Buf.data) n
  let _ ← ioDecRef a
  return r

def validateUtf8 (a : USize) : BaseIO UInt8 := do
  let n ← ioLoadW a Buf.size
  let (q, _) ← validate (a + Buf.data) n 0 0 wordMax
  return if q == n then 1 else 0

@[inline] def unbox (x : USize) : USize := x >>> 1

@[inline] def cmpCode (c : UInt8) (n m : USize) : UInt8 :=
  if c != 1 then c else if n < m then 0 else if m < n then 2 else 1

@[inline] def cmpBytes (p q n m : USize) : BaseIO UInt8 := do
  return cmpCode (← ioCmp p q (min n m)) n m

def stringCompare (a b : USize) : BaseIO UInt8 := do
  cmpBytes (a + Str.chars) (b + Str.chars) ((← ioLoadW a Buf.size) - 1) ((← ioLoadW b Buf.size) - 1)

def stringLt (a b : USize) : BaseIO UInt8 := do return if (← stringCompare a b) == 0 then 1 else 0

def stringEqCold (a b : USize) : BaseIO UInt8 := do
  return if ← ioEq (a + Str.chars) (b + Str.chars) (← ioLoadW a Buf.size) then 1 else 0

def byteArrayCompare (a b : USize) : BaseIO UInt8 := do
  cmpBytes (a + Buf.data) (b + Buf.data) (← ioLoadW a Buf.size) (← ioLoadW b Buf.size)

def byteArrayLt (a b : USize) : BaseIO UInt8 := do return if (← byteArrayCompare a b) == 0 then 1 else 0

def stringMemcmpCompare (a b l r n : USize) : BaseIO UInt8 :=
  ioCmp (a + Str.chars + unbox l) (b + Str.chars + unbox r) (unbox n)

def stringMemcmp (a b l r n : USize) : BaseIO UInt8 := do
  return if ← ioEq (a + Str.chars + unbox l) (b + Str.chars + unbox r) (unbox n) then 1 else 0

def stringMemcmpLt (a b l r n : USize) : BaseIO UInt8 := do
  return if (← stringMemcmpCompare a b l r n) == 0 then 1 else 0

def TextSpec : Prop :=
  (∀ w : UInt64, (contCount w).toNat = ((List.range 8).filter fun k => (w >>> (8 * k).toUInt64).toUInt8 &&& 0xC0 == 0x80).length) ∧
  (∀ (c : UInt8) (n m : USize), c ≤ 2 →
    cmpCode c n m = if c = 1 then (match compare n m with | .lt => 0 | .eq => 1 | .gt => 2) else c)

def copyStringIO (s cap : USize) : BaseIO USize := copyString s cap
def copySArrayIO (a cap : USize) : BaseIO USize := copySArray a cap
def copyExpandArrayIO (a : USize) (expand : Bool) : BaseIO USize := copyExpandArray a expand
def arrayPushIO (a v : USize) : BaseIO USize := arrayPush a v
def mkStringIO (s : USize) : BaseIO USize := mkString s
def sarrayEqColdIO (a b : USize) : BaseIO UInt8 := sarrayEqCold a b

end HplRt.Copy
