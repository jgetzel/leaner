import Leaner.Annot
import Leaner.Annot.Expect
structure P where
  x : Float
  y : Float
  vx : Float
  vy : Float
  tag : UInt8
deriving Inhabited, Repr

structure Q where
  b : Bool
  h : UInt16
  pq : UInt32 × Float
  w : UInt64
deriving Inhabited, Repr

def mkP (k : Nat) : P := { x := k.toFloat, y := 2 * k.toFloat, vx := 1, vy := 0.5, tag := k.toUInt8 }

@[expect decl,
  c "^/\\* Array \\(P\\), planar: one plane per field, plane k at capacity \\* offset_k: f0:double@0, f1:double@8, f2:double@16, f3:double@24, f4:uint8_t@32 \\*/$",
  c "^/\\* Array \\(Q\\), planar: one plane per field, plane k at capacity \\* offset_k: f2.f1:double@0, f3:uint64_t@8, f2.f0:uint32_t@16, f1:uint16_t@20, f0:uint8_t@22 \\*/$",
  c "^/\\* Array \\(R\\), planar: one plane per field, plane k at capacity \\* offset_k: f0:float@0, f1:float@4, f2:float@8, f3:float@12 \\*/$",
  noc "Array \\(S\\), planar",
  c "^typedef struct \\{ double f0; double f1; double f2; \\} hpl_s15274238017166320228;$",
  noc "\\(\\(hpl_s[0-9]*\\*\\)lean_sarray_cptr" except "\\(\\(hpl_s15274238017166320228\\*\\)lean_sarray_cptr",
  c "_uset_u\\(x_[0-9]*, x_[0-9]*, x_[0-9]*, ~\\(uint64_t\\)0x1c\\);" in "step\\.spec_0\\._redArg\\._hpl_t\\._hpl_fast$",
  c "_uset_u\\(x_[0-9]*, x_[0-9]*, x_[0-9]*, ~\\(uint64_t\\)0x7\\);" in "qs\\.spec_1\\._redArg\\._hpl_t\\._hpl_fast$",
  c "_set_bang\\(x_[0-9]*, x_[0-9]*, x_[0-9]*, ~\\(uint64_t\\)0x1b\\);",
  c "_uset_u\\(x_[0-9]*, x_[0-9]*, x_[0-9]*, ~\\(uint64_t\\)0x4\\);",
  herr "^soa\tArray \\(P\\)\tplanes\t[^\t]*main\\.spec_0[^\t]*\tx_[0-9]+\treads 4 of 5 fields$" under "!--explain",
  herr "^soa\tArray \\(Q\\)\tplanes\t[^\t]*qs[^\t]*\tx_[0-9]+\treads 2 of 4 fields$" under "!--explain",
  herr "^soa\tArray \\(R\\)\tplanes\t[^\t]*stepRs[^\t]*\tx_[0-9]+\twrites 3 of 4 fields$" under "!--explain",
  herr "^soa\tArray \\(S\\)\tkept\t[^\t]*pairs[^\t]*\tx_[0-9]+\treads (3 of 3 fields|the whole element)$" under "!--explain",
  variant "-Z disable=soa",
  noc "planar" under "-Z disable=soa"]
def build (n : Nat) : Array P := Id.run do
  let mut a : Array P := Array.mkEmpty 1
  for k in [0:n] do
    a := a.push (mkP k)
  return a

@[expect decl]
def step (ps : Array P) (dt : Float) : Array P := Id.run do
  let mut ps := ps
  for i in [0:ps.size] do
    let p := ps[i]!
    ps := ps.set! i { p with x := p.x + dt * p.vx, y := p.y + dt * p.vy }
  return ps

@[expect decl]
def sumX (ps : Array P) : Float := Id.run do
  let mut s := 0
  for i in [0:ps.size] do
    s := s + ps[i]!.x + ps[i]!.tag.toFloat
  return s

@[expect decl]
def ops (n : Nat) : Array P × Array P := Id.run do
  let a := build n
  let b := a.set! 0 { a[0]! with vx := 7 }
  let b := b.swapIfInBounds 1 (n - 1)
  let b := b.swapIfInBounds 0 (n + 5)
  let b := b.pop
  let b := b ++ (Array.replicate 3 (mkP 99))
  let b := b ++ a
  let c := b.set! (b.size + 1) (mkP 5)
  let d := c[c.size + 2]!
  (a, c.push d)

@[expect decl]
def qs (n : Nat) : Array Q := Id.run do
  let mut a : Array Q := #[]
  for k in [0:n] do
    a := a.push { b := k % 2 == 0, h := k.toUInt16 * 3, pq := (k.toUInt32 + 1, k.toFloat / 4), w := k.toUInt64 * 1000 }
  for i in [0:a.size] do
    let q := a[i]!
    a := a.set! i { q with w := q.w + q.h.toUInt64 }
  return a

@[expect decl]
def nonlin (n : Nat) : Array P × Array P :=
  let a := (Array.replicate n (mkP 3)).markLinear
  let b := a.set! 0 (mkP 4)
  (a, b)

@[expect decl]
def copied (ps : Array P) : Array P × Array P :=
  (ps, (copy ps).set! 1 { ps[1]! with y := -1 })

@[noinline, expect decl] def bumpU (ps : unique (Array P)) : unique (Array P) := ps.set! 0 { ps[0]! with x := 100 }

@[expect decl]
def viaCopy (n : Nat) : Array P × Array P :=
  let (a, b) := copied (build n)
  (bumpU (copy a), b)

structure R where
  px : Float32
  py : Float32
  vx : Float32
  vy : Float32
deriving Inhabited, Repr

def stepR (r : R) : R :=
  let vy := r.vy - 0.5
  let py := r.py + vy
  if py < 0.0 then { px := r.px + r.vx, py := -py, vx := r.vx, vy := -vy * 0.5 }
  else { px := r.px + r.vx, py := py, vx := r.vx, vy := vy }

@[expect decl]
def rs (n : Nat) : Array R := (Array.range n).map fun k => { px := k.toFloat32, py := (k % 3).toFloat32, vx := 1, vy := 0.25 }
@[expect decl]
def stepRs (a : Array R) : Array R := a.map stepR
@[expect decl]
def sumR (a : Array R) : Float32 := a.foldl (fun s r => s + r.px + r.py + r.vx + r.vy) 0

structure S where
  x : Float
  v : Float
  m : Float
deriving Inhabited, Repr

@[expect decl]
def pairs (a : Array S) : Array S := Id.run do
  let mut a := a
  for i in [0:a.size] do
    for j in [i+1:a.size] do
      let si := a[i]!
      let sj := a[j]!
      let d := si.x - sj.x
      a := a.set! i { si with v := si.v - d * sj.m }
      a := a.set! j { sj with v := sj.v + d * si.m }
  return a

@[expect run, exec env "LEAN_ABORT_ON_NONLINEAR=1" exit 1 stderr "markLinear. was used non-linearly"]
def main (args : List String) : IO UInt32 := do
  let n := 9 + args.length
  let mut ps := build n
  for _ in [0:3] do
    ps := step ps 0.25
  IO.println s!"{sumX ps} {repr ps[n - 1]!}"
  let (a, c) := ops n
  IO.println s!"{a.size} {c.size} {repr (c.map (·.x))} {repr (c.map (·.tag))} {repr c[0]!}"
  IO.println s!"{repr (qs 7)}"
  let (c1, c2) := viaCopy 5
  IO.println s!"{repr (c1.map (·.x))} {repr (c1.map (·.y))} {repr (c2.map (·.y))}"
  let (a, b) := nonlin 4
  IO.println s!"{a.size} {repr b[0]!.x}"
  let mut r := rs (n + 4)
  for _ in [0:5] do
    r := stepRs r
  IO.println s!"{sumR r} {repr r[2]!}"
  let s := pairs ((Array.range 5).map fun k => { x := k.toFloat, v := 0, m := 1 + k.toFloat })
  IO.println s!"{repr (s.map (·.v))}"
  return 0
