import Leaner.Annot
structure Token where
  kind : UInt8
  start : Nat
  stop : Nat
  val : UInt64
deriving Inhabited

def isLetter (c : UInt8) : Bool := 'a'.toNat.toUInt8 ≤ c && c ≤ 'z'.toNat.toUInt8
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

partial def scanIdent (buf : ByteArray) (start pos : Nat) (h : UInt64) : Token :=
  if pos < buf.size && isLetter buf[pos]! then
    scanIdent buf start (pos + 1) (h * 31 + buf[pos]!.toUInt64)
  else { kind := 1, start, stop := pos, val := h }

partial def scanNum (buf : ByteArray) (start pos : Nat) (v : UInt64) : Token :=
  if pos < buf.size && isDigit buf[pos]! then
    scanNum buf start (pos + 1) (v * 10 + (buf[pos]! - 48).toUInt64)
  else { kind := 2, start, stop := pos, val := v }

partial def next (buf : ByteArray) (pos : Nat) : Token :=
  if pos >= buf.size then { kind := 0, start := pos, stop := pos, val := 0 }
  else
    let c := buf[pos]!
    if c == 32 then next buf (pos + 1)
    else if isLetter c then scanIdent buf pos pos 7
    else if isDigit c then scanNum buf pos pos 0
    else { kind := 3, start := pos, stop := pos + 1, val := c.toUInt64 }

partial def lex (buf : @& ByteArray) (pos : Nat) (acc : UInt64) : UInt64 :=
  let t := next buf pos
  if t.kind == 0 then acc
  else lex buf t.stop (acc * 1000003 + t.val + t.kind.toUInt64 + (t.stop - t.start).toUInt64)

@[noinline] def gen (n : Nat) : unique ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n * 6)
  let mut x : UInt64 := 12345
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    let r := x >>> 33
    let len := (r >>> 2) % 6 + 1
    match r % 3 with
    | 0 =>
      for j in [0:len.toNat] do b := b.push (97 + ((r >>> (3 + j).toUInt64) % 26).toUInt8)
      b := b.push 32
    | 1 =>
      for j in [0:len.toNat] do b := b.push (48 + ((r >>> (3 + j).toUInt64) % 10).toUInt8)
      b := b.push 32
    | _ => b := b.push (40 + ((r >>> (3 : UInt64)) % 8).toUInt8)
  return b

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 2000000
  let buf := gen n
  let t0 ← IO.monoNanosNow
  let sum := lex buf 0 0
  let t1 ← IO.monoNanosNow
  IO.println s!"{sum} {t1 - t0}"
  return 0
