import Leaner.Annot.Expect
structure Poly where
  words : Array UInt64
  deriving Inhabited

namespace Poly

def isZero (p : Poly) : Bool := p.words.size == 0

def degree? (p : Poly) : Option Nat :=
  if p.words.size == 0 then none else
    let w := p.words[p.words.size - 1]!
    some (64 * (p.words.size - 1) + (63 - w.toNat.log2))

def add (p q : Poly) : Poly := Id.run do
  let n := max p.words.size q.words.size
  let mut r := Array.replicate n (0 : UInt64)
  for i in [0:n] do
    r := r.set! i (p.words.getD i 0 ^^^ q.words.getD i 0)
  return ⟨r⟩

def mulWords (a b : Array UInt64) : Array UInt64 := Id.run do
  let mut r := Array.replicate (a.size + b.size) (0 : UInt64)
  for i in [0:a.size] do
    for j in [0:b.size] do
      r := r.modify (i + j) (· ^^^ (a[i]! * b[j]!))
  return r

def mul (p q : Poly) : Poly := ⟨mulWords p.words q.words⟩

def divModAux (q : Poly) (fuel : Nat) (quot rem : Poly) : Poly × Poly :=
  match fuel with
  | 0 => (quot, rem)
  | fuel + 1 =>
    match rem.degree?, q.degree? with
    | some rd, some qd =>
      if rd < qd then (quot, rem)
      else divModAux q fuel (quot.add ⟨#[1]⟩) (rem.add q)
    | _, _ => (quot, rem)

def mod (p q : Poly) : Poly := (divModAux q 8 ⟨#[]⟩ p).2

structure Field (f : Poly) where
  val : Poly
  ok : val.words.size < 100

def Field.mul (f : Poly) (a b : Field f) : Field f :=
  let r := mod (a.val.mul b.val) f
  if h : r.words.size < 100 then ⟨r, h⟩ else ⟨⟨#[]⟩, by decide⟩

def sameList (p q : Poly) : Bool := p.words.toList == q.words.toList

def allSame (f : Poly) (xs : Array (Field f)) (i : Nat) (y : Poly) : Bool :=
  if h : i < xs.size then sameList xs[i].val y && allSame f xs (i + 1) y else true
termination_by xs.size - i

def Field.pow (f : Poly) (a : Field f) (k : Nat) : Field f :=
  go ⟨⟨#[1]⟩, by decide⟩ a k
where
  go (acc base : Field f) (k : Nat) : Field f :=
    if hk : k = 0 then acc
    else
      let acc' := if k % 2 = 1 then Field.mul f acc base else acc
      go acc' (Field.mul f base base) (k / 2)
  termination_by k
  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)

end Poly

@[expect hout "." under "--report --only conv-loop" × 0]
def main (args : List String) : IO Unit :=
  let f : Poly := ⟨#[7, 1]⟩
  let r := Poly.Field.pow f ⟨⟨#[3, 5]⟩, by decide⟩ (20 + args.length)
  IO.println (r.val.words, Poly.allSame f #[r, r] 0 r.val)
