def build (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:n] do s := s ++ toString (i % 10)
  return s

def climb (start step : Nat) (k : Nat) : List Nat := Id.run do
  let mut x := start
  let mut out := []
  for _ in [0:k] do
    out := x :: out
    x := x + step
  return out.reverse

def ints (start : Int) (step : Int) (k : Nat) : List Int := Id.run do
  let mut x := start
  let mut out := []
  for _ in [0:k] do
    out := x :: out
    x := x + step
  return out.reverse

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def k64 : List UInt64 := [0xDEADBEEF00000001, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 7]
def kopt : Option UInt64 := some 0x1234567800000009
def kf : List Float := [1.5e300, -2.25, 3.0e-300, 2^40 + 0.5]

inductive Tr where
  | leaf
  | node (l : Tr) (v : Nat) (r : Tr)

def mkTr : Nat → Nat → Tr
  | 0, _ => .leaf
  | d + 1, s => .node (mkTr d (2 * s)) s (mkTr d (2 * s + 1))

def sumTr : Tr → Nat
  | .leaf => 0
  | .node l v r => sumTr l + v + sumTr r

inductive Ls where
  | nil
  | cons (h : Nat) (t : Ls)

def mkLs : Nat → Ls
  | 0 => .nil
  | n + 1 => .cons (n * n) (mkLs n)

def sumLs : Ls → Nat
  | .nil => 0
  | .cons h t => h + sumLs t

def churn (k : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0:k] do
    acc := acc + sumTr (mkTr 10 i) + sumLs (mkLs (500 + i))
  return acc

def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let s := build n
  let l := s.toList
  IO.println s!"{l.length} {s.length} {(l.map Char.toNat).foldl (· + ·) 0}"
  let a : Array Char := s.toList.toArray
  IO.println s!"{a.size} {a[5]!} {(String.ofList a.toList).length}"
  let o : Option UInt32 := if n > 3 then some 4000000000 else none
  IO.println s!"{o} {(4000000000 : UInt32).toNat + 1} {(2:Nat)^31} {(2:Nat)^32 - 1} {(2^62 : Nat) * 4}"
  IO.println s!"{(2147483647 : Nat) + 1} {(1073741823 : Int) + 1} {(-1073741824 : Int) - 1}"
  IO.println s!"usize {(4294967295 : USize) + 1} {(2^31 : Nat).toUSize} {(2^32 + 5 : Nat).toUSize} {USize.size}"
  IO.println s!"nat {climb (2^31 - 3) n.succ 4} {climb (2^32 - 2) 1 4} {climb (2^63 - 2) 1 4} {climb (2^64 - 2) 1 4}"
  IO.println s!"int {ints (2^30 - 2) 1 4} {ints (-(2^30) + 1) (-1) 4} {ints (2^62) (2^62) 3} {ints (-(2^63)) (-(n : Int)) 2}"
  let b := fact (20 + n)
  IO.println s!"big {b} {b / fact 19} {b % 1000000007} {b / 2^40} {b * b - b} {Nat.gcd b (2^70 * 3)} {b >>> 33} {b <<< 31} {b &&& (2^40 - 1)} {b.log2}"
  let ib : Int := -(b : Int) - 3
  IO.println s!"bigint {ib} {ib / 7} {ib % 7} {ib.tdiv 7} {ib.tmod 7} {ib + b} {ib * ib / (b : Int)} {Int.toNat (-ib)}"
  let u : UInt64 := 0xFFFFFFFF00000001 + n.toUInt64
  IO.println s!"u64 {u} {u * u} {u / 3} {u % 1000003} {u >>> 31} {u.toNat + 1} {(u.toNat * 3).toUInt64}"
  let us : Array UInt32 := (Array.range (n + 3)).map fun i => (4294967295 - i).toUInt32
  IO.println s!"u32 {us} {us.foldl (fun acc x => acc + x.toNat) 0} {us.map (·.toUInt64 * 3)}"
  let f : Float := (2^53 + 1 : Nat).toFloat
  IO.println s!"float {f} {(b.toFloat)} {f.toUInt64} {(1e19 : Float).toUInt64} {Float.ofScientific 12345678901234567890 true 9}"
  IO.println s!"static {k64} {kopt} {kf} {k64.map (·.toNat)} {k64.foldl (· + ·) 0}"
  IO.println s!"cells {churn (n + 13)}"
  IO.println s!"str {(toString (2^100 : Nat)).length} {"héllo wörld".length} {"héllo".utf8ByteSize} {String.join (List.replicate 3 (toString b))|>.length}"
