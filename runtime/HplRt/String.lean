module

public import HplRt.StringMachine
public import HplRt.Loop

@[expose] public section

namespace HplRt.String

def getMulti (s : @& String) (i : Nat) (c : UInt8) : Char :=
  let sz := s.utf8ByteSize
  let cont (k : Nat) (h : k < sz) : UInt32 := (s.getUTF8Byte ⟨k⟩ (by simpa [String.Pos.Raw.lt_iff] using h)).toUInt32 &&& 0x3F
  let ch (r : UInt32) : Char := if h : r.isValidChar then ⟨r, h⟩ else default
  let c := c.toUInt32
  if c &&& 0xE0 == 0xC0 then
    if h : i + 1 < sz then
      let r := ((c &&& 0x1F) <<< 6) ||| cont (i + 1) h
      if r ≥ 0x80 then ch r else default
    else default
  else if c &&& 0xF0 == 0xE0 then
    if h : i + 2 < sz then
      let r := ((c &&& 0x0F) <<< 12) ||| (cont (i + 1) (by omega) <<< 6) ||| cont (i + 2) h
      if r ≥ 0x800 then ch r else default
    else default
  else if c &&& 0xF8 == 0xF0 then
    if h : i + 3 < sz then
      let r := ((c &&& 0x07) <<< 18) ||| (cont (i + 1) (by omega) <<< 12) ||| (cont (i + 2) (by omega) <<< 6) ||| cont (i + 3) h
      if r ≥ 0x10000 then ch r else default
    else default
  else default

@[inline] def get (s : @& String) (p : @& String.Pos.Raw) : Char :=
  let i := index s p.byteIdx
  if h : i < size s then
    let c := byte s i h
    if c < 0x80 then Char.ofUInt8 c else getMulti s i.toNat c
  else default

@[inline] def width (c : UInt8) : USize :=
  if c &&& 0xE0 == 0xC0 then 2 else if c &&& 0xF0 == 0xE0 then 3 else if c &&& 0xF8 == 0xF0 then 4 else 1

@[inline] def next (s : @& String) (p : @& String.Pos.Raw) : String.Pos.Raw :=
  let i := index s p.byteIdx
  if h : i < size s then
    let c := byte s i h
    if c < 0x80 then ⟨(i + 1).toNat⟩ else ⟨(i + width c).toNat⟩
  else ⟨p.byteIdx + 1⟩

@[inline] def push (s : String) (c : Char) : String :=
  if c.val < 0x80 then pushByte (reserve s 1 5) c.val.toUInt8
  else pushChar (reserve s 4 5) c

@[inline] def append (s : String) (t : @& String) : String :=
  let n := size t
  copy (reserve s n n) t 0 n (length t)

def count (s : @& String) (e : USize) (he : e ≤ size s) (i acc : USize) : USize :=
  Id.run <| Loop.upLt i e acc (fun j hj acc =>
    let c := byte s j (USize.lt_of_lt_of_le hj he)
    pure (.next (if c &&& 0xC0 == 0x80 then acc else acc + 1))) pure

@[inline] def isFirst (c : UInt8) : Bool :=
  c &&& 0x80 == 0 || c &&& 0xE0 == 0xC0 || c &&& 0xF0 == 0xE0 || c &&& 0xF8 == 0xF0

@[inline] def piece (s : @& String) (b e : USize) (he : e ≤ size s) : String := copy (alloc (e - b)) s b e (count s e he b 0)

@[inline] def extractRaw (s : @& String) (b e : @& String.Pos.Raw) : String :=
  let n := size s
  let bi := index s b.byteIdx
  if hb : bi < n then
    let ei := bound s e.byteIdx
    if bi < ei && isFirst (byte s bi hb) then
      if he : ei < n then
        if isFirst (byte s ei he) then piece s bi ei (USize.le_of_lt he) else piece s bi n (USize.le_refl _)
      else piece s bi n (USize.le_refl _)
    else ""
  else ""

def extract (s : @& String) (b e : @& String.Pos.Raw) : String :=
  let n := size s
  let bi := bound s b.byteIdx
  let ei := bound s e.byteIdx
  if he : ei ≤ n then
    if bi < ei then copy (alloc (ei - bi)) s bi ei (count s ei he bi 0) else ""
  else String.Pos.Raw.extract s b e

def mkAux : List Char → String → String
  | [], s => s
  | c :: cs, s => mkAux cs (push s c)

@[inline] def mk (cs : List Char) : String := mkAux cs ""

def ofUSize (n : @& USize) : String :=
  let top := Id.run <| Loop.down 20 1 (fun _ p => pure (if p ≤ n / 10 then .next (p * 10) else .done p)) pure
  Id.run <| Loop.down 20 (n, top, "") (fun _ (n, p, s) =>
    let q := n / p
    let s := push s (Char.ofUInt8 (48 + q.toUInt8))
    pure (if p == 1 then .done s else .next (n - q * p, p / 10, s))) fun (_, _, s) => pure s

@[inline] def charWidth (c : UInt32) : USize :=
  if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4

@[inline] def setAt {m : Type → Type} [Monad m] (s : α) (n i : USize) (c : UInt32)
    (read : i < n → m UInt8) (replace : i < n → USize → USize → USize → m α) : m α := do
  if h : i < n then
    let b ← read h
    if isFirst b then
      let old := width b
      let w := charWidth c
      if i + old ≤ n then return ← replace h (i + old) w (n - old + w)
  return s

def set (s : String) (p : @& String.Pos.Raw) (c : Char) : String :=
  let i := index s p.byteIdx
  Id.run <| setAt s (size s) i c.val (fun h => pure (byte s i h)) fun h e _ out =>
    let k := count s i (USize.le_of_lt h) 0 0
    let dst := copy (alloc (max out (i + 4))) s 0 i k
    pure (copy (pushChar dst c) s e (size s) (length s - k - 1))

def nextFastCold (i : USize) (c : UInt8) : USize := ((i + width c) <<< 1) ||| 1

def prevFirst (s : @& String) (i : USize) : USize :=
  Id.run <| Loop.down i i (fun _ j => pure (if h : j < size s then (if isFirst (byte s j h) then .done j else .next (j - 1)) else .done j)) pure

def prev (s : @& String) (p : @& String.Pos.Raw) : String.Pos.Raw :=
  let b := bound s p.byteIdx
  if b == size s + 1 then ⟨p.byteIdx - 1⟩ else if b == 0 then ⟨0⟩ else ⟨(prevFirst s (b - 1)).toNat⟩

def isValidPos (s : @& String) (p : @& String.Pos.Raw) : Bool :=
  let i := index s p.byteIdx
  if h : i < size s then isFirst (byte s i h) else bound s p.byteIdx == size s

def decEq (s t : @& String) : Bool :=
  let n := size s
  if h : n = size t then
    Id.run <| Loop.upLt 0 n () (fun i hi _ => pure (if byte s i hi == byte t i (h ▸ hi) then .next () else .done false)) fun _ => pure true
  else false

def lt (s t : @& String) : Bool :=
  Id.run <| Loop.upLt 0 (size s) () (fun i hi _ =>
    if ht : i < size t then
      let a := byte s i hi
      let b := byte t i ht
      pure (if a == b then .next () else .done (a < b))
    else pure (.done false)) fun _ => pure (size s < size t)

def PosSpec : Prop :=
  Machine → ∀ (s : String) (p : String.Pos.Raw), prev s p = String.Pos.Raw.prev s p ∧ isValidPos s p = String.Pos.Raw.isValid s p

end HplRt.String
