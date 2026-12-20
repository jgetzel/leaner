module

public import HplRt.Mem
public import HplRt.Layout
public import HplRt.Loop
public import HplRt.Nat

@[expose] public section

namespace HplRt.Hash
open HplRt.Layout
open HplRt.Mem (ioLoad8 ioLoadW ioLoad64)

@[inline] def mul : UInt64 := 0xc6a4a7935bd1e995

@[inline] def word (h k : UInt64) : UInt64 :=
  let k := k * mul
  let k := (k ^^^ (k >>> 47)) * mul
  (h ^^^ k) * mul

@[inline] def final (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 47)) * mul
  h ^^^ (h >>> 47)

variable {m : Type → Type} [Monad m]

@[inline] def tailByte (load8 : USize → m UInt8) (e i : USize) : m UInt64 := do
  return (← load8 (e + i)).toUInt64 <<< (8 * i).toUInt64

@[inline] def murmur (load64 : USize → m UInt64) (load8 : USize → m UInt8) (n : USize) (seed : UInt64) : m UInt64 := do
  let h ← Loop.up 0 (n / 8) (seed ^^^ (n.toUInt64 * mul)) (fun j h => do return .next (word h (← load64 (8 * j)))) pure
  let r := n &&& 7
  if r == 0 then return final h
  let e := n - r
  let t ← if r < 4 then
      if r == 1 then tailByte load8 e 0
      else if r == 2 then do pure ((← tailByte load8 e 0) ||| (← tailByte load8 e 1))
      else do pure ((← tailByte load8 e 0) ||| (← tailByte load8 e 1) ||| (← tailByte load8 e 2))
    else do
      let lo := (← tailByte load8 e 0) ||| (← tailByte load8 e 1) ||| (← tailByte load8 e 2) ||| (← tailByte load8 e 3)
      if r == 4 then pure lo
      else if r == 5 then do pure (lo ||| (← tailByte load8 e 4))
      else if r == 6 then do pure (lo ||| (← tailByte load8 e 4) ||| (← tailByte load8 e 5))
      else do pure (lo ||| (← tailByte load8 e 4) ||| (← tailByte load8 e 5) ||| (← tailByte load8 e 6))
  return final ((h ^^^ t) * mul)

def string (s : USize) : BaseIO UInt64 := do
  let p := s + Str.chars
  murmur (ioLoad64 p) (ioLoad8 p) ((← ioLoadW s Buf.size) - 1) 11

def byteArray (a : USize) : BaseIO UInt64 := do
  let p := a + Buf.data
  murmur (ioLoad64 p) (ioLoad8 p) (← ioLoadW a Buf.size) 11

def leWord (bs : List UInt8) : UInt64 := bs.foldr (fun b w => (w <<< 8) ||| b.toUInt64) 0

def ref (seed : UInt64) (bs : List UInt8) : UInt64 :=
  let n := bs.length
  let h := (List.range (n / 8)).foldl (fun h j => word h (leWord ((bs.drop (8 * j)).take 8))) (seed ^^^ (n.toUInt64 * mul))
  let t := bs.drop (n / 8 * 8)
  final (if t.isEmpty then h else (h ^^^ leWord t) * mul)

def natRef (a : Nat) : UInt64 :=
  match (List.range (Nat.limbCount a)).map (fun i => (a >>> (64 * i)).toUInt64) with
  | [] => 0
  | w :: ws => ws.foldl mixHash w

def HashSpec : Prop :=
  (∀ (seed : UInt64) (bs : List UInt8), bs.length < USize.size →
    Id.run (murmur (fun o => pure (leWord ((bs.drop o.toNat).take 8))) (fun o => pure (bs.getD o.toNat 0)) bs.length.toUSize seed) =
      ref seed bs) ∧
  (HplRt.Nat.Machine → ∀ a : Nat, HplRt.Nat.hash a = natRef a)

end HplRt.Hash
