import Leaner.Annot.Expect
import Std.Data.HashMap

@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure Pt where
  x : Float
  y : Float
  n : UInt8
  tag : Nat
  deriving Inhabited

inductive Tree where
  | leaf
  | node (l : Tree) (v : UInt64) (r : Tree)
  deriving Inhabited

inductive Color where
  | red | green | blue

structure Wrap where
  v : UInt64
  ok : v = v := rfl

@[noinline, expect decl] def ptMove (p : Pt) (d : Float) : Pt := { p with x := p.x + d, n := p.n + 1, tag := p.tag + 1 }
@[noinline, expect decl] def ptDot (p q : Pt) : Float := p.x * q.x + p.y * q.y + p.n.toFloat + (p.tag + q.tag).toFloat
@[noinline, expect decl] def wrapAdd (a b : Wrap) : Wrap := ⟨a.v + b.v, rfl⟩

@[expect decl] partial def treeBuild (d : UInt64) (s : UInt64) : Tree :=
  if d == 0 then .leaf else .node (treeBuild (d - 1) (s * 3 + 1)) s (treeBuild (d - 1) (s * 5 + 2))
@[expect decl] def treeSum : Tree → UInt64
  | .leaf => 0
  | .node l v r => treeSum l + v * 7 + treeSum r
@[expect decl] def treeMirror : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node (treeMirror r) (v + 1) (treeMirror l)
@[noinline, expect decl] def colorNext : Color → Color
  | .red => .green | .green => .blue | .blue => .red
@[noinline, expect decl] def colorCode (c : Color) (k : UInt32) : UInt32 :=
  match colorNext c with | .red => k | .green => k * 2 | .blue => k + 9
@[noinline, expect decl] def optAdd (a b : Option UInt64) : Option UInt64 :=
  match a, b with
  | some x, some y => some (x + y)
  | some x, none => some x
  | _, _ => none
@[expect decl] def listSum : List UInt64 → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => listSum xs (acc + x)
@[noinline, expect decl] partial def listBuild (n : UInt64) (acc : List UInt64) : List UInt64 :=
  if n == 0 then acc else listBuild (n - 1) (n * n :: acc)

inductive WordList where
  | nil
  | cons (word : UInt64) (rest : WordList)

@[expect decl] def wordSum : WordList → UInt64 → UInt64
  | .nil, acc => acc
  | .cons x xs, acc => wordSum xs (acc + x)
@[noinline, expect decl] partial def wordBuild (n : UInt64) (acc : WordList) : WordList :=
  if n == 0 then acc else wordBuild (n - 1) (.cons (n * n) acc)

@[noinline, expect decl] def listSlotSum (n : UInt64) : IO UInt64 := do
  let ref ← IO.mkRef (listBuild n [])
  return listSum (← ref.get) 0

@[noinline, expect decl] def arrSum (a : Array UInt64) : UInt64 := Id.run do
  let mut s := 0
  for i in [0:a.size] do s := s + a[i]! * (i.toUInt64 + 1)
  return s
@[noinline, expect decl] def arrBuild (n : Nat) (s : UInt64) : Array UInt64 := Id.run do
  let mut a := #[]
  for i in [0:n] do a := a.push (i.toUInt64 * s)
  if a.size > 0 then a := a.set! 0 7
  return a
@[noinline, expect decl] def arrShared (a : Array UInt64) : UInt64 :=
  let b := a.set! 0 99
  a[0]! * (1000 : UInt64) + b[0]! + b.size.toUInt64
@[noinline, expect decl] def arrPts (ps : Array Pt) : Float := Id.run do
  let mut s := 0.0
  for p in ps do s := s + p.x * p.y + p.tag.toFloat
  return s
@[noinline, expect decl] def arrSwapLoop (a : Array UInt64) (n : Nat) : Array UInt64 := Id.run do
  let mut a := a
  for i in [0:n] do
    if h : i + 1 < a.size then a := a.swap i (i + 1)
  return a

@[noinline, expect decl] def baSum (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:b.size] do s := s * 31 + b[i]!.toUInt64
  return s
@[noinline, expect decl] def baBuild (n : Nat) (k : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do b := b.push (i.toUInt8 * k)
  return b
@[noinline, expect decl] def baBump (b : ByteArray) : ByteArray := if b.size > 0 then b.set! 0 (b[0]! + 1) else b.push 1
@[noinline, expect decl] def faScale (f : FloatArray) (k : Float) : FloatArray := Id.run do
  let mut f := f
  for i in [0:f.size] do f := f.set! i (f[i]! * k)
  return f.push k
@[noinline, expect decl] def faSum (f : FloatArray) : Float := Id.run do
  let mut s := 0.0
  for x in f do s := s + x
  return s

@[noinline, expect decl] def whileTwo (n : UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  let mut i : UInt64 := 0
  while i < n do
    s := s + i * i
    i := i + 1
  return s
@[noinline, expect decl] def forThree (n : Nat) : UInt64 × Float := Id.run do
  let mut a : UInt64 := 1
  let mut b : Float := 0.5
  let mut c : Nat := 0
  for i in [0:n] do
    a := a * 3 + i.toUInt64
    b := b * 1.5 - c.toFloat
    c := c + i
  return (a + c.toUInt64, b)
@[noinline, expect decl] def pairSwap (p : UInt64 × Nat) : Nat × UInt64 := (p.2 + 1, p.1 * 2)

@[noinline, expect decl] def hmRun (n : Nat) (s : UInt64) : UInt64 := Id.run do
  let mut m : Std.HashMap UInt64 UInt64 := {}
  let mut s := s
  for i in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let k := (s >>> 40) &&& 0xFF
    m := m.insert k (m.getD k 0 + i.toUInt64)
    if i % 4 == 3 then m := m.erase k
  let mut sum : UInt64 := 0
  for (k, v) in m do sum := sum + k * 31 + v
  return sum * 1000003 + m.size.toUInt64
@[noinline, expect decl] def natStr (n : Nat) : Nat := (toString (n * n)).length + n

@[noinline, expect decl] def natMix (a b : Nat) : Nat := (a * 100000000000000000000 + b) / (b + 1) + a % (b + 3) - b
@[noinline, expect decl] def natRange (a n : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [a:a + n] do s := s * 7 + (i % 1000).toUInt64
  return s
@[noinline, expect decl] partial def natLoop (n : Nat) (acc : Nat) : Nat := if n == 0 then acc else natLoop (n - 1) (acc * 3 + n)

set_option linter.unusedVariables false in
@[noinline, expect decl] def unusedPs (a : Array UInt64) (b : UInt64) (c : Nat) (t : Tree) : UInt64 := b * 3
set_option linter.unusedVariables false in
@[noinline, expect decl] def constFn (x : Nat) (p : Pt) : UInt64 := 7
@[noinline, expect decl] def callsUnused (a : Array UInt64) (n : Nat) (p : Pt) : UInt64 :=
  unusedPs a n.toUInt64 n (treeBuild 2 5) + constFn n p + a.size.toUInt64

@[noinline, expect decl] def listArr (n big : Nat) : Nat :=
  let t := (List.range (n % 7)).map (· + big)
  let l := (n + big) :: (n + 1) :: t
  let a := l.toArray
  let b := t.toArray
  a.foldl (· + ·) 0 + b.foldl (· + ·) 0 * 3 + b.size + t.length

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def workload (seed : UInt64) : IO UInt64 := do
  let mut s := seed
  let mut ck : UInt64 := 0
  for r in [0:40] do
    s := lcg s
    let f := (s >>> 11).toFloat / 9007199254740992.0
    let n := (s % 50).toNat + r
    let big : Nat := if r % 2 == 0 then 0 else 2 ^ 70
    let p : Pt := { x := f, y := f * 2 + 1, n := s.toUInt8, tag := n + big }
    let q := ptMove p 1.25
    let tr := treeBuild (s % 6) s
    let tm := treeMirror tr
    let arr := arrBuild n s
    let pts := #[p, q, ptMove q f]
    let ba := baBuild n s.toUInt8
    let fa := (arrBuild (n % 7) 3).foldl (fun acc x => acc.push x.toFloat) (FloatArray.emptyWithCapacity 0)
    let o1 : Option UInt64 := if s % 3 == 0 then none else some s
    let o2 : Option UInt64 := if s % 5 == 0 then none else some (s >>> 3)
    let c := match s % 3 with | 0 => Color.red | 1 => .green | _ => .blue
    let w := wrapAdd ⟨s, rfl⟩ ⟨n.toUInt64, rfl⟩
    let lst := listBuild (s % 20) []
    let words := wordBuild (s % 20) .nil
    let listTotal := listSum lst 0
    let listSlotTotal ← listSlotSum (s % 20)
    unless listTotal == wordSum words 0 && listTotal == listSlotTotal do
      throw (IO.userError "list sums differ")
    let (a3, b3) := forThree n
    let (ps1, ps2) := pairSwap (s, n)
    let line := s!"{(ptMove p f).x.toBits} {(ptMove p f).tag} {(ptDot p q).toBits} {w.v} \
      {treeSum tr} {treeSum tm} {(treeMirror tm |> treeSum)} {colorCode c s.toUInt32} \
      {optAdd o1 o2} {listTotal} {arrSum arr} {arrShared arr} {arrSum arr} {(arrPts pts).toBits} \
      {arrSum (arrSwapLoop arr n)} {arrSum arr} {baSum ba} {baSum (baBump ba)} {baSum ba} \
      {(faSum (faScale fa f)).toBits} {(faSum fa).toBits} {whileTwo (s % 1000)} {a3} {b3.toBits} \
      {ps1} {ps2} {hmRun (n * 7) s} {natStr (n + big)} {natMix (n + big) (n / 3 + big)} {natLoop (n % 30) (n + big)} \
      {natRange (n + big) (n % 9)} {pairSwap (s, n + big)} {callsUnused arr (n + big) p} {listArr n big}"
    IO.println line
    ck := ck + line.length.toUInt64
  return ck

@[expect flags "--runtime" "lean", run,
  out "^leak 0 0$",
  c "= lean_array_mk\\(" of "lean",
  c "= hpl_l_List_toArrayAux___redArg___hpl__lib[A-Za-z0-9_]*\\(" in "^listArr\\._hpl_fast$" × 2,
  noc "= (lean_array_mk|lean_list_to_array)\\(",
  c "= hpl_l_List_toArrayAux___redArg___hpl__lib[A-Za-z0-9_]*\\(" in "^listArr\\._hpl_fast$" under "-Z disable=native,namerules" × 2,
  noc "= (lean_array_mk|lean_list_to_array)\\(" under "-Z disable=native,namerules"]
def main (args : List String) : IO UInt32 := do
  let seed := 42 + args.length.toUInt64
  IO.println s!"checksum {← workload seed}"
  let a ← liveBlocks
  IO.println s!"checksum {← workload seed}"
  let b ← liveBlocks
  IO.println s!"checksum {← workload seed}"
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  return 0
