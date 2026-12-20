import Leaner.Annot.Expect
structure P where
  x : Float32
  y : Float32
  vx : Float32
  vy : Float32
  k : UInt32
  deriving Inhabited

def near (a b : P) : Bool :=
  let dx := a.x - b.x
  let dy := a.y - b.y
  dx * dx + dy * dy < 4.0

inductive T where
  | leaf (ids : Array Nat)
  | node (l r : T)

@[expect emitted,
  c "." in "^(.*T\\.cnt\\._hpl_pa(\\._hpl)?)$",
  c "." in "^(.*fold\\._at_\\.T\\.cnt\\.spec_0\\._hpl_pa(\\._hpl|\\._hpl_slow)?)$",
  c "hpl_l_T_cnt___hpl__pa\\(" in "^((.*main|.*fold\\._at_\\.main\\.spec_[0-9]*)(\\._hpl)?)$"]
def T.cnt (ps : Array P) (i : Nat) (e : P) : T → Nat
  | .leaf ids => ids.foldl (fun n j => if j > i && near e ps[j]! then n + 1 else n) 0
  | .node l r => (if e.x < 8.0 then cnt ps i e l else 0) + (if e.y >= 2.0 then cnt ps i e r else 0)

structure Q where
  w : Array Float
  s : Float

@[expect emitted, c "." in "^(.*sumQ\\._hpl_pa(\\._hpl)?)$"]
def sumQ (q : Q) (n : Nat) (acc : Float) : Float := if n = 0 then acc else sumQ q (n - 1) (acc + q.w[n % q.w.size]! * q.s)

@[noinline, expect emitted, c "sumQ___hpl__pa" in "^(.*useQ(\\._hpl)?)$"] def useQ (q : Q) (n : Nat) : Float := sumQ q n 0.0

structure S6 where
  a : Array Nat
  b : Array Nat
  c : Array Nat
  d : Array Nat
  e : Array Nat
  f : Array Nat

@[expect emitted, c "." in "^(.*sum6\\._hpl_pa(\\._hpl)?)$",
  c "\\(lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*, lean_object\\* (restrict )?x_[0-9]*\\) \\{$" in "^(.*sum6\\._hpl_pa(\\._hpl)?)$"]
def sum6 (s : S6) (n acc : Nat) : Nat :=
  if n = 0 then acc else
  sum6 s (n - 1) (acc + s.a[n % s.a.size]! + s.b[n % s.b.size]! + s.c[n % s.c.size]! + s.d[n % s.d.size]! + s.e[n % s.e.size]! + s.f[n % s.f.size]!)

@[noinline, expect emitted, c "sum6___hpl__pa" in "^(.*use6(\\._hpl)?)$"] def use6 (s : S6) (n : Nat) : Nat := sum6 s n 0

structure Wd where
  parts : Array Float
  balls : Array Nat
  k : Float

@[noinline, expect emitted, c "." in "^(.*bump\\._hpl_pa(\\._hpl)?)$"]
def bump (w : Wd) : Array Float :=
  let k := w.k
  let n := w.balls.size.toFloat
  w.parts
    |>.modify 0 (· + k)
    |>.modify 1 (· * k + n)
    |>.modify 2 (fun x => if x > k then x - k else x + k)
    |>.modify 3 (· / (k + 1.0))

@[noinline, expect emitted, c "bump___hpl__pa" in "^(.*runBump.*)$", noc "bump\\(" in "^(.*runBump.*)$"]
def runBump (w : Wd) (n : Nat) : Array Float := Id.run do
  let mut ps := w.parts
  for _ in [0:n] do
    ps := bump { w with parts := ps }
  return ps

def rnd (r : UInt32) : UInt32 :=
  let r := r ^^^ (r <<< 13)
  let r := r ^^^ (r >>> 17)
  r ^^^ (r <<< 5)

def mkPs (n : Nat) : Array P := Id.run do
  let mut r : UInt32 := 2463534242
  let mut ps := #[]
  for i in [0:n] do
    r := rnd r
    let a := (r >>> 8).toFloat32 / 1048576.0
    r := rnd r
    let b := (r >>> 8).toFloat32 / 4194304.0
    ps := ps.push { x := a, y := b, vx := 0.0, vy := 0.0, k := i.toUInt32 }
  return ps

@[expect run, allocs +hpl "40 2000" -hpl "40 1000" ≤ 50, allocs +lean "40 2000" -lean "40 1000" ≥ 1000]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 40
  let ps := mkPs n
  let t := T.node (.leaf ((Array.range (n / 2)).push (n + 3))) (.node (.leaf ((Array.range n).extract (n / 2) n)) (.leaf #[1, 2, 3]))
  let c := (Array.range n).foldl (fun c i => c + t.cnt ps i ps[i]!) 0
  IO.println s!"cnt {n}: {c}"
  for i in [0:4] do IO.println s!"cnt {i}: {t.cnt ps i ps[i]!}"
  let q : Q := { w := #[1.5, 2.0, 0.25], s := 3.0 }
  IO.println s!"useQ {useQ q 7} {useQ { q with s := 0.5 } 10} {useQ q 0}"
  let s6 : S6 := { a := #[1, 2], b := #[3], c := #[4, 5, 6], d := #[7], e := #[8, 9], f := #[10, n] }
  IO.println s!"use6 {use6 s6 9} {use6 { s6 with f := #[2^70] } 4} {use6 s6 0}"
  let wd : Wd := { parts := #[0.5, 1.0, 1.5, 2.0], balls := #[n], k := 0.25 }
  let m := (args[1]? >>= String.toNat?).getD 3
  IO.println s!"runBump {runBump wd m} {wd.parts} {runBump { wd with parts := #[] } m}"
