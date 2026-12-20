namespace SemCases

def litNat (n : Nat) : Nat := n + 41
def litBig (n : Nat) : Nat := n + 18446744073709551621
def litStr (s : String) : String := s ++ "lit"
def litU8 (x : UInt8) : UInt8 := x + 200
def litU16 (x : UInt16) : UInt16 := x + 60000
def litU32 (x : UInt32) : UInt32 := x + 4000000000
def litU64 (x : UInt64) : UInt64 := x + 18000000000000000000
def litUSize (x : USize) : USize := x + 7
def litFloat (x : Float) : Float := x + 2.5

inductive Color where | red | green | blue
deriving Repr
def colorOf (n : Nat) : Color := if n % 3 == 0 then .red else if n % 3 == 1 then .green else .blue
def colorIdx : Color → Nat | .red => 10 | .green => 20 | .blue => 30
def enumRoundTrip (n : Nat) : Nat := colorIdx (colorOf n)

structure Mixed where
  name : String
  count : Nat
  big : UInt64
  small : UInt8
  half : UInt16
  word : USize
  ratio : Float
  flag : Bool

def mkMixed (s : String) (n : Nat) (a : UInt64) (b : UInt8) : Mixed :=
  { name := s, count := n, big := a, small := b, half := b.toUInt16 * 3, word := a.toUSize, ratio := n.toFloat, flag := n % 2 == 0 }
def mixedSum (s : String) (n : Nat) (a : UInt64) (b : UInt8) : Nat × UInt64 × String :=
  let m := mkMixed s n a b
  (m.count + m.small.toNat + m.half.toNat + (if m.flag then 1 else 0) + m.ratio.toUInt64.toNat, m.big + m.word.toUInt64, m.name)

structure Wrap where
  val : Nat
  pos : val ≥ 0
def wrapAdd (n : Nat) : Nat := let w : Wrap := ⟨n * 2, Nat.zero_le _⟩; w.val + 1

def caseBool (b : Bool) (n : Nat) : Nat := if b then n * 2 else n + 7
def caseOpt (o : Option Nat) : Nat := match o with | some n => n + 1 | none => 0
def caseList (xs : List Nat) : Nat := match xs with | [] => 0 | [a] => a | a :: b :: _ => a * b
def caseDefault (n : Nat) : String :=
  match colorOf n with
  | .red => "r"
  | _ => "other"

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
def Tree.insert : Tree → Nat → Tree
  | .leaf, x => .node .leaf x .leaf
  | .node l v r, x => if x < v then .node (l.insert x) v r else .node l v (r.insert x)
def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum
def treeSum (xs : List Nat) : Nat := (xs.foldl Tree.insert .leaf).sum

def joinShared (a b : Nat) : Nat :=
  let x := if a < b then a + 1 else b * 2
  x * x + a
def loopSum (n : Nat) : Nat := go n 0
where go : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => go k (acc + k)

def addThree (a b c : Nat) : Nat := a + b * c
def papUse (xs : List Nat) (k : Nat) : List Nat := xs.map (addThree k 2)
def pick (b : Bool) : Nat → Nat → Nat := if b then (· + ·) else (· * ·)
def overApply (b : Bool) (x y : Nat) : Nat := pick b x y
def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def fvarApp (k x : Nat) : Nat := applyTwice (· + k) x
def foldArr (xs : Array Nat) : Nat := xs.foldl (· + ·) 0

def table : Array Nat := #[3, 1, 4, 1, 5, 9, 2, 6]
def constRead (i : Nat) : Nat := table[i % 8]! + table.size

def swapPair (p : Nat × UInt64) : UInt64 × Nat := (p.2 + 1, p.1 + 1)
def boxedScalars (xs : List UInt64) : UInt64 := xs.foldl (· + ·) 0
def optFloat (o : Option Float) : Float := (o.map (· * 2.0)).getD 1.0

def strOps (s t : String) : Nat × String × Bool := (s.length + t.length, s.push 'x' ++ t, s == t)
def arrOps (xs : Array Nat) (i : Nat) (v : Nat) : Array Nat × Nat := ((xs.push v).set! (i % (xs.size + 1)) i, xs.size)
def intOps (a b : Int) : Int × Int × Bool := (a * b - a, a / (b + 1), a < b)
def natOps (a b : Nat) : Nat × Nat × Nat × Bool := (a - b, a / (b + 1), a % (b + 1), a == b)
def floatOps (x y : Float) : Float × Bool × UInt64 := (x * y + x / 3.0, x < y, x.toUInt64)
def u64Ops (a b : UInt64) : UInt64 × UInt64 × Bool := (a * b ^^^ a, a >>> (b % 64), a ≤ b)
def listOps (xs : List Nat) : List Nat × Nat := (xs.reverse.filter (· % 2 == 0), xs.length)

def arrGet (xs : Array Nat) (i : Nat) : Nat := if h : i < xs.size then xs[i] else 0
def arrGetBang (xs : Array Nat) (i : Nat) : Nat := xs[i]!
def arrUget (xs : Array Nat) (i : USize) : Nat := if h : i.toNat < xs.size then xs.uget i h else 0
def arrSet (xs : Array Nat) (i v : Nat) : Array Nat := if h : i < xs.size then xs.set i v h else xs
def arrUset (xs : Array Nat) (i : USize) (v : Nat) : Array Nat := if h : i.toNat < xs.size then xs.uset i v h else xs
def arrSetBang (xs : Array Nat) (i v : Nat) : Array Nat := xs.set! i v
def arrSwap (xs : Array Nat) (i j : Nat) : Array Nat := if h : i < xs.size ∧ j < xs.size then xs.swap i j h.1 h.2 else xs
def bytesGet (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
def bytesUget (b : ByteArray) (i : USize) : UInt8 := if h : i.toNat < b.size then b.uget i h else 0
def bytesSet (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray := if h : i < b.size then b.set i v h else b
def bytesUset (b : ByteArray) (i : USize) (v : UInt8) : ByteArray := if h : i.toNat < b.size then b.uset i v h else b
def floatsGet (f : FloatArray) (i : Nat) : Float := if h : i < f.size then f[i] else 0
def floatsUget (f : FloatArray) (i : USize) : Float := if h : i.toNat < f.size then f.uget i h else 0
def floatsSet (f : FloatArray) (i : Nat) (v : Float) : FloatArray := if h : i < f.size then f.set i v h else f
def floatsUset (f : FloatArray) (i : USize) (v : Float) : FloatArray := if h : i.toNat < f.size then f.uset i v h else f
def panicked (n : Nat) : Nat := if n > 5 then panic! "big" else n
def emptyArr (n : Nat) : Array Nat := (Array.mkEmpty n).push n

end SemCases
