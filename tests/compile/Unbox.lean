import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

structure Body where
  x : Float
  y : Float
  vx : Float
  vy : Float
  m : Float
deriving Inhabited

structure Cell where
  k : UInt64
  c : UInt8
  ok : Bool
  w : UInt32
  h : UInt16
  z : USize
deriving Inhabited

structure Nest where
  p : UInt64 × Float
  c : Cell
  t : UInt32
deriving Inhabited

@[noinline, expect decl] def bodies (n : Nat) (s : Float) : Array Body := Id.run do
  let mut bs := Array.replicate n (default : Body)
  for i in [0:n] do
    bs := bs.set! i { x := s * i.toFloat, y := s + 1, vx := 0.5, vy := -0.25, m := 1 + i.toFloat }
  return bs

@[noinline, expect decl] def stepB (bs : Array Body) (dt : Float) : Array Body := Id.run do
  let mut bs := bs
  for i in [0:bs.size] do
    let b := bs[i]!
    bs := bs.set! i { b with x := b.x + dt * b.vx, y := b.y + dt * b.vy, vx := b.vx * 0.99 }
  return bs

@[noinline, expect decl] def energyB (bs : Array Body) : Float := Id.run do
  let mut e := 0.0
  for b in bs do
    e := e + 0.5 * b.m * (b.vx * b.vx + b.vy * b.vy) + b.x - b.y
  return e

@[noinline, expect decl] def simulate (n k : Nat) (s : Float) : Float := Id.run do
  let mut bs := bodies n s
  for _ in [0:k] do
    bs := stepB bs 0.01
  return energyB bs

@[noinline, expect decl] def sharedB (bs : Array Body) : Float :=
  let b2 := bs.set! 0 { bs[0]! with x := 100 }
  energyB b2 + energyB bs + (bs.push default).size.toFloat + energyB bs

@[noinline, expect decl] def oob (bs : Array Body) (i : Nat) : Float :=
  (bs.set! (i + 50) default)[i + 70]!.x + bs[i]!.m

@[noinline, expect decl] def cells (n : Nat) (s : UInt64) : Array Cell := Id.run do
  let mut a : Array Cell := #[]
  for i in [0:n] do
    a := a.push { k := s + i.toUInt64, c := (s + i.toUInt64).toUInt8, ok := i % 3 == 0,
                  w := i.toUInt32 * 7, h := i.toUInt16, z := i.toUSize }
  a := a.swapIfInBounds 0 (n - 1)
  a := a.swapIfInBounds 0 (n + 5)
  if n > 2 then a := a.pop
  return a ++ a

@[noinline, expect decl] def cellSum (a : Array Cell) : UInt64 :=
  a.foldl (fun (s : UInt64) c => s + c.k + c.c.toUInt64 + (if c.ok then 1 else 0) + c.w.toUInt64 +
    c.h.toUInt64 + c.z.toUInt64) 0

@[noinline, expect decl] def cellGet (a : Array Cell) (i : Nat) : UInt64 :=
  (a.getD i default).k + (a[i]?.map (·.w.toUInt64)).getD 9 + (a.back?.map (·.k)).getD 3

@[noinline, expect decl] def u64s (n : Nat) (s : UInt64) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (s * i.toUInt64)
  for i in [0:n] do
    a := a.set! i (a[i]! + a[(i + 1) % n]!)
  return a

@[noinline, expect decl] def u64Sum (a : Array UInt64) : UInt64 := a.foldl (· + ·) 0

@[noinline, expect decl] def floats (n : Nat) (f : Float) : Array Float := (Array.replicate n f).push (f * 3)

@[noinline, expect decl] def floatDot (a b : Array Float) : Float := Id.run do
  let mut s := 0.0
  for i in [0:min a.size b.size] do
    s := s + a[i]! * b[i]!
  return s

@[noinline, expect decl] def loopState (n : UInt64) : UInt64 × Float := Id.run do
  let mut a : UInt64 := 0
  let mut b : Float := 1
  let mut c : UInt32 := 3
  let mut i : UInt64 := 0
  while i < n do
    a := a + i * 3
    b := b * 1.0001
    c := c ^^^ i.toUInt32
    i := i + 1
  return (a + c.toUInt64, b)

@[noinline, expect decl] def nest (p : UInt64 × Float) (c : Cell) : Nest :=
  { p := (p.1 + c.k, p.2 * 2), c := { c with w := c.w + 1 }, t := c.w }

@[noinline, expect decl] def nestSum (n : Nest) : UInt64 := n.p.1 + n.p.2.toUInt64 + n.c.k + n.t.toUInt64 + n.c.z.toUInt64

@[noinline, expect decl] def optPair (p : UInt64 × Float) (b : Bool) : Option (UInt64 × Float) :=
  if b then some (p.1 * 2, p.2) else none

@[noinline, expect decl] def optUse (o : Option (UInt64 × Float)) : UInt64 :=
  match o with
  | some p => p.1 + p.2.toUInt64
  | none => 5

@[noinline, expect decl] def twoEmpty (x : UInt64) (f : Float) : Nat :=
  ((#[] : Array UInt64).push x).size + ((#[] : Array Float).push f).size +
    ((#[] : Array Cell).push default).size

@[noinline, expect decl] def condPush (x : UInt64) : Nat :=
  let a := (#[] : Array UInt64).push 1
  let a := if x % 3 == 0 then a.push x else a
  (a.push x).size + a[(x % 2).toNat]!.toNat

structure NatPt where
  a : UInt64
  n : Nat
  deriving Inhabited

@[noinline, expect decl] def emptyNat (x : UInt64) : UInt64 :=
  let us := (#[] : Array UInt64).push x
  let ps := (#[] : Array NatPt).push ⟨x, x.toNat⟩
  us.foldl (· + ·) 0 + ps[0]!.a + ps[0]!.n.toUInt64

@[nospecialize, expect decl] partial def revLoop (a : Array UInt64) (n : Nat) (f : Array UInt64 → Array UInt64) : Array UInt64 :=
  if n == 0 then a else revLoop ((f a).push 1) (n - 1) f

@[expect decl] def genS (n : Nat) (s : UInt64) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity n
  let mut x := s
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    a := a.push (x >>> 16)
  return a

structure ArrAcc where
  xs : Array UInt64
  n : Nat
  s : UInt64

@[expect decl] def accLoop (n : Nat) (s : UInt64) : ArrAcc := Id.run do
  let mut a : ArrAcc := { xs := #[], n := 0, s }
  for i in [0:n] do
    a := { a with xs := a.xs.push (a.s + i.toUInt64), n := a.n + i, s := a.s * 3 + 1 }
  return a

@[expect decl] def accShare (n : Nat) (s : UInt64) : Nat × Nat × UInt64 :=
  let b := accLoop n s
  let c : ArrAcc := { b with xs := b.xs.push 7, n := b.n + 1 }
  (b.xs.size, c.xs.size, b.xs.foldl (· + ·) 0 + c.xs.foldl (· * 3 + ·) c.s)

def digitRun (s : ByteArray) (i : Nat) (v : UInt64) : Option (UInt64 × Nat) := Id.run do
  let mut v := v
  let mut j := i
  while j < s.size do
    if s[j]! < 48 then return some (v, j)
    v := v * 10 + (s[j]! - 48).toUInt64
    j := j + 1
  return some (v, j)

@[expect decl] def digitsAt (s : ByteArray) (i : Nat) : Option (UInt64 × Nat) := do
  let (w, j) ← digitRun s i 0
  if j == i then none else some (w, j)

@[noinline, expect decl] def touch (_bs : Array Body) : IO Unit := pure ()

@[noinline, expect decl] def held (n : Nat) (s : Float) : IO (Nat × Float) := do
  let a ← liveBlocks
  let bs := bodies n s
  touch bs
  let b ← liveBlocks
  return (b - a, energyB bs)

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def workload (seed : UInt64) : IO UInt64 := do
  let mut s := seed
  let mut ck : UInt64 := 0
  for r in [0:30] do
    s := lcg s
    let f := (s >>> 11).toFloat / 9007199254740992.0
    let n := (s % 20).toNat + r % 3 + 1
    let bs := bodies n f
    let cs := cells n s
    let c : Cell := { k := s, c := s.toUInt8, ok := s % 2 == 0, w := s.toUInt32, h := s.toUInt16, z := s.toUSize }
    let line := s!"{(simulate n (r % 5) f).toBits} {(sharedB bs).toBits} {(energyB bs).toBits} \
      {(oob bs (n % 4)).toBits} {cellSum cs} {cellGet cs (r % 7)} {cs.size} {u64Sum (u64s n s)} \
      {(floatDot (floats n f) (floats (n + 1) 2.5)).toBits} {(loopState (s % 1000)).1} \
      {(loopState (s % 1000)).2.toBits} {nestSum (nest (s, f) c)} {optUse (optPair (s, f) (s % 3 == 0))} \
      {twoEmpty s f} {condPush s} {emptyNat s} {(stepB bs 0.5).size} {revLoop (u64s n s) (r % 4) (·.eraseIdxIfInBounds 0)} {(genS n s).foldl (· + ·) 0} \
      {(accLoop n s).n} {(accLoop n s).s} {(accLoop n s).xs.size} {accShare n s} \
      {repr (digitsAt s!"{s % 1000} {s}".toUTF8 (r % 5))}"
    IO.println line
    ck := ck + line.length.toUInt64
  return ck

@[expect run,
  out "^leak 0 0$",
  err "^blocks-held 1$",
  c "^/\\* Body \\*/$" "^typedef struct \\{ double f0; double f1; double f2; double f3; double f4; \\} (hpl_s[0-9]*);$" "…" "_replicate\\(b_lean_obj_arg c, \\1 v\\) \\{$" "…" "^lean_object\\* a = lean_alloc_sarray\\(sizeof\\(\\1\\), n, n\\);",
  c "hpl_a[0-9]*_|= hpl_l_" in "^bodies(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(0, 0, 40\\)|hpl_s[0-9]+_box\\(|lean_box_float|lean_array_(get|set|push)\\(" in "^bodies(\\._hpl)?$",
  c "hpl_a[0-9]*_|= hpl_l_" in "^stepB(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(0, 0, 40\\)|hpl_s[0-9]+_box\\(|lean_box_float|lean_array_(get|set|push)\\(" in "^stepB(\\._hpl)?$",
  c "hpl_a[0-9]+_usize\\(" in "^energyB\\._hpl$",
  c "hpl_a[0-9]+_uget\\(" in "energyB\\.spec_0\\._hpl$",
  noc "(lean|hpl)_alloc_ctor\\(0, 0, 40\\)|hpl_s[0-9]+_box\\(|lean_box_float|lean_array_(get|set|push)\\(" in "fn:double (hpl_)?l_(energyB|[^ (]*00energyB_spec__0)\\(",
  c "hpl_l_energyB\\(" in "^simulate(\\._hpl)?$",
  noc "(lean|hpl)_alloc_ctor\\(0, 0, 40\\)|hpl_s[0-9]+_box\\(|lean_box_float|lean_array_(get|set|push)\\(" in "fn:double (hpl_)?l_simulate\\(",
  herr "keeps its arrays|inside a loop" under "--decl genS --decl accLoop" × 0,
  noc "_box\\(|_unbox\\(|(lean|hpl)_alloc_ctor" in "^(.*genS.*_hpl)$" under "--decl genS --decl accLoop",
  prof "\"event\":\"unique\",\"fn\":\"condPush[^\"]*\",\"kind\":\"uniq\".*\"count\":[1-9]" under "-Z disable=unique",
  noc "_push\\(|_mk_empty\\(" in "^twoEmpty$" under "--profile -Z disable=unique",
  prof "\"event\":\"unique\",\"fn\":\"twoEmpty[^\"]*\",\"kind\":\"uniq\"" under "-Z disable=unique" × 0,
  prof "\"fn\":\"[^\"]*(genS|accLoop)[^\"]*\",\"kind\":\"uniq\"" under "-Z disable=unique" × 0,
  prof "\"event\":\"out-of-bounds\".*\"site\":\"oob[^\"]*\",\"count\":[1-9]" under "-Z disable=unique",
  c "->flat\\)" in "^revLoop\\._hpl_(slow|fast)$",
  noc "hpl_a[0-9]+_(box|unbox)m?\\(|__hpl__(to|from)__lean_" in "^revLoop\\._hpl_(slow|fast)$",
  c "lean_apply_1\\(" in "^revLoop\\._hpl_(slow|fast)$" under "--decl revLoop --strict-layout -Z disable=flatclo",
  c "hpl_a[0-9]+_push\\(" in "^revLoop\\._hpl_(slow|fast)$" under "--decl revLoop --strict-layout -Z disable=flatclo",
  noc "->flat\\)|hpl_a[0-9]+_(box|unbox)m?\\(|__hpl__(to|from)__lean_" in "^revLoop\\._hpl_(slow|fast)$" under "--decl revLoop --strict-layout -Z disable=flatclo",
  herr "^leaner: error" under "--decl revLoop --strict-layout" × 0]
def main (args : List String) : IO UInt32 := do
  let seed := 7 + args.length.toUInt64
  IO.println s!"checksum {← workload seed}"
  let a ← liveBlocks
  IO.println s!"checksum {← workload seed}"
  let b ← liveBlocks
  IO.println s!"checksum {← workload seed}"
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  let (h, e) ← held (100 + args.length) 1.5
  IO.println s!"held energy {e.toBits}"
  IO.eprintln s!"blocks-held {h}"
  return 0
