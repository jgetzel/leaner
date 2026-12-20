module
public import Leaner.Annot
public import Leaner.Annot.CLayout

public section

@[c_layout] structure Ent where
  x : Float32
  y : Float32
  vx : Float32
  vy : Float32
  t : Float32
  kind : UInt32
  deriving Inhabited

@[c_layout] structure St where
  px : Float32
  py : Float32
  vx : Float32
  vy : Float32
  level : UInt32
  coins : UInt32
  coins0 : UInt32
  deaths : UInt32
  mode : UInt32
  ground : UInt32
  face : UInt32
  shake : Float32
  rng : UInt32
  pnext : UInt32
  tick : UInt32

def LW : Nat := 80
def LH : Nat := 18
def NE : Nat := 16
def NP : Nat := 256
def P0 : Nat := LW * LH + NE
def S0 : Nat := P0 + NP
def T : Float32 := 32.0
def PW : Float32 := 24.0
def PH : Float32 := 30.0
def ES : Float32 := 28.0
def BS : Float32 := 6.0
def DT : Float32 := 1.0 / 120.0

def rnd (r : UInt32) : UInt32 :=
  let r := r ^^^ (r <<< 13)
  let r := r ^^^ (r >>> 17)
  r ^^^ (r <<< 5)

def unit (r : UInt32) : Float32 := (r >>> 8).toFloat32 / 16777216.0

def levels : Array (Array String) := #[
  #["", "", "", "", "", "", "", "", "", "", "",
    "                              ooo",
    "                             #####                         ooo",
    "            ooo                             o  o          #####",
    "           #####       ##                  ###  ###                    #",
    " P      #          E   ##       ^^                 E             E    ##     G",
    "####################################   ######################   ################",
    "####################################   ######################   ################"],
  #["", "", "", "", "", "", "", "", "",
    "                                        ooo",
    "                                       #####",
    "                    o                                   o   o   o",
    "                   ###         ####           ###",
    "             ###                      E                ##  ##  ##",
    "        ###            ##           #####                              ###",
    " P                E         ^^             ^^^    E                 ^^   E    G",
    "###########   ###########################################   ####################",
    "###########   ###########################################   ####################"],
  #["", "", "", "", "", "", "",
    "                                                              o",
    "                                                             ###",
    "                         o",
    "                        ###              o o o          ###       ###",
    "               o                E",
    "              ###             #####   #########    ##                  ##",
    "      o                                                                    o",
    "     ###   ##       ###                              E          ^     ####",
    " P            ^^^        E  ^^    ^^^^^^^^^^^   E  ######    ########         G",
    "########   #########   ##########################################   ############",
    "########   #########   ##########################################   ############"]]

def kindOf (c : UInt8) : UInt32 :=
  if c == '#'.toUInt8 then 1 else if c == 'o'.toUInt8 then 2 else if c == 'G'.toUInt8 then 3 else if c == '^'.toUInt8 then 4 else 0

def load (s : St) (es : Array Ent) : St × Array Ent := Id.run do
  let lvl := levels[s.level.toNat]!
  let mut es := es
  let mut s := { s with vx := 0.0, vy := 0.0, mode := 1, ground := 0 }
  let mut ne := 0
  for i in [LW * LH : P0] do
    es := es.set! i { x := 0.0, y := 0.0, vx := 0.0, vy := 0.0, t := 0.0, kind := 0 }
  for r in [0:LH] do
    let row := lvl[r]!.toUTF8
    for c in [0:LW] do
      let ch := if c < row.size then row[c]! else 32
      let x := c.toFloat32 * T
      let y := r.toFloat32 * T
      es := es.set! (r * LW + c) { x := x, y := y, vx := 0.0, vy := 0.0, t := 0.0, kind := kindOf ch }
      if ch == 'P'.toUInt8 then
        s := { s with px := x + 4.0, py := y + 2.0 }
      if ch == 'E'.toUInt8 && ne < NE then
        es := es.set! (LW * LH + ne) { x := x + 2.0, y := y + 4.0, vx := -60.0, vy := 0.0, t := 0.0, kind := 5 }
        ne := ne + 1
  return (s, es)

def tileIx (x y : Float32) : Nat := (y / T).toUInt32.toNat * LW + (x / T).toUInt32.toNat

def tileAt (es : Array Ent) (x y : Float32) : UInt32 :=
  if x < 0.0 || x >= LW.toFloat32 * T then 1
  else if y < 0.0 || y >= LH.toFloat32 * T then 0
  else es[tileIx x y]!.kind

def solid (es : Array Ent) (x y : Float32) : Bool := tileAt es x y == 1

def tileLeft (v : Float32) : Float32 := (v / T).floor * T

def moveX (es : Array Ent) (s : St) : St :=
  let nx := s.px + s.vx * DT
  let y1 := s.py + PH - 0.01
  if s.vx > 0.0 && (solid es (nx + PW) s.py || solid es (nx + PW) y1) then
    { s with px := tileLeft (nx + PW) - PW, vx := 0.0 }
  else if s.vx < 0.0 && (solid es nx s.py || solid es nx y1) then
    { s with px := tileLeft nx + T, vx := 0.0 }
  else { s with px := nx }

def moveY (es : Array Ent) (s : St) : St :=
  let ny := s.py + s.vy * DT
  let x1 := s.px + PW - 0.01
  if s.vy >= 0.0 && (solid es s.px (ny + PH) || solid es x1 (ny + PH)) then
    { s with py := tileLeft (ny + PH) - PH, vy := 0.0, ground := 1 }
  else if s.vy < 0.0 && (solid es s.px ny || solid es x1 ny) then
    { s with py := tileLeft ny + T, vy := 0.0, ground := 0 }
  else { s with py := ny, ground := 0 }

def die (s : St) : St := { s with deaths := s.deaths + 1, coins := s.coins0, mode := 0, shake := 12.0 }

def burst (s : St) (es : Array Ent) (n : Nat) (x y spd up life : Float32) (kind : UInt32) : St × Array Ent := Id.run do
  let mut es := es
  let mut r := s.rng
  let mut p := s.pnext
  for _ in [0:n] do
    let r1 := rnd r
    r := rnd r1
    es := es.set! (P0 + p.toNat % NP)
      { x := x, y := y, vx := (unit r1 - 0.5) * spd, vy := -(unit r) * up, t := life * (0.5 + 0.5 * unit r1), kind := kind }
    p := p + 1
  return ({ s with rng := r, pnext := p }, es)

def touch (s : St) (es : Array Ent) (x y : Float32) : St × Array Ent :=
  let k := tileAt es x y
  if k == 2 then ({ s with coins := s.coins + 1 }, es.modify (tileIx x y) ({ · with kind := 0 }))
  else if k == 3 && s.mode == 1 then
    let l := s.level + 1
    ({ s with level := l, coins0 := s.coins, mode := if l.toNat < levels.size then 0 else 2 }, es)
  else if k == 4 && s.mode == 1 then (die s, es)
  else (s, es)

def enemies (s : St) (es : Array Ent) : St × Array Ent := Id.run do
  let mut s := s
  let mut es := es
  for i in [LW * LH : P0] do
    let e := es[i]!
    if e.kind == 5 then
      let nx := e.x + e.vx * DT
      let ahead := if e.vx > 0.0 then nx + ES else nx
      let e := if solid es ahead (e.y + 14.0) || !solid es ahead (e.y + ES + 2.0) then { e with vx := -e.vx } else { e with x := nx }
      let hit := s.px < e.x + ES && e.x < s.px + PW && s.py < e.y + ES && e.y < s.py + PH
      if hit && s.vy > 0.0 && s.py + PH - e.y < 16.0 then
        es := es.set! i { e with kind := 0 }
        let (s', es') := burst { s with vy := -400.0, shake := 6.0 } es 12 (e.x + 14.0) (e.y + 14.0) 400.0 300.0 0.6 9
        s := s'
        es := es'
      else
        es := es.set! i e
        if hit && s.mode == 1 then s := die s
  return (s, es)

def step (s : St) (input : UInt32) (es : Array Ent) : St × Array Ent :=
  if input &&& 8 != 0 then load { s with level := 0, coins := 0, coins0 := 0, deaths := 0 } es
  else if s.mode == 0 then load s es
  else if s.mode == 2 then ({ s with vx := 0.0, vy := 0.0 }, es)
  else
    let vx : Float32 := (if input &&& 2 != 0 then 220.0 else 0.0) - (if input &&& 1 != 0 then 220.0 else 0.0)
    let jump := input &&& 4 != 0
    let jumped := jump && s.ground == 1
    let vy := if jumped then -620.0
      else if !jump && s.vy < -200.0 then -200.0
      else min 900.0 (s.vy + 1800.0 * DT)
    let face := if vx < 0.0 then 1 else if vx > 0.0 then 0 else s.face
    let s1 := moveY es (moveX es { s with vx := vx, vy := vy, face := face })
    if s1.py > LH.toFloat32 * T then (die s1, es) else
    let (s, es) := if jumped || (s.ground == 0 && s1.ground == 1 && vy > 300.0)
      then burst s1 es 5 (s1.px + PW * 0.5) (s1.py + PH - 2.0) 160.0 70.0 0.35 6 else (s1, es)
    let (s, es) := touch s es (s.px + 2.0) (s.py + 2.0)
    let (s, es) := touch s es (s.px + PW - 2.0) (s.py + 2.0)
    let (s, es) := touch s es (s.px + 6.0) (s.py + PH - 4.0)
    let (s, es) := touch s es (s.px + PW - 6.0) (s.py + PH - 4.0)
    enemies s es

def particles (es : Array Ent) : Array Ent := Id.run do
  let mut es := es
  for i in [P0 : min es.size S0] do
    let e := es[i]!
    if e.kind != 0 then
      let t := e.t - DT
      es := es.set! i (if t <= 0.0 then { e with kind := 0 }
        else { e with x := e.x + e.vx * DT, y := e.y + e.vy * DT, vy := e.vy + 500.0 * DT, t := t })
  return es

def spawnBall (r : UInt32) : Ent :=
  let r1 := rnd r
  let r2 := rnd r1
  { x := unit r * (LW.toFloat32 * T - BS), y := unit r1 * 160.0, vx := (unit r2 - 0.5) * 240.0, vy := 0.0, t := unit (rnd r2), kind := 8 }

def ball (es : Array Ent) (e : Ent) (r : UInt32) : Ent :=
  let vy := min 900.0 (e.vy + 900.0 * DT)
  let nx := e.x + e.vx * DT
  let hitx := solid es (if e.vx > 0.0 then nx + BS else nx) (e.y + BS * 0.5)
  let x := if hitx then e.x else nx
  let vx := if hitx then -e.vx else e.vx
  let ny := e.y + vy * DT
  if ny > LH.toFloat32 * T then { spawnBall r with t := e.t }
  else if vy > 0.0 && solid es (x + BS * 0.5) (ny + BS) then
    { e with x := x, y := tileLeft (ny + BS) - BS, vx := vx, vy := -(250.0 + unit r * 350.0) }
  else if vy < 0.0 && solid es (x + BS * 0.5) ny then { e with x := x, vx := vx, vy := 0.0 }
  else { e with x := x, y := ny, vx := vx, vy := vy }

def stress (rng : UInt32) (es : Array Ent) : UInt32 × Array Ent := Id.run do
  let mut es := es
  let mut r := rng
  for i in [S0 : es.size] do
    r := rnd r
    let e := es[i]!
    es := es.set! i (if e.kind == 8 then ball es e r else spawnBall r)
  return (r, es)

@[noinline]
def update (s : St) (input : UInt32) (es : Array Ent) : St × Array Ent :=
  let c0 := s.coins
  let d0 := s.deaths
  let (s, es) := step s input es
  let cx := s.px + PW * 0.5
  let cy := s.py + PH * 0.5
  let (s, es) := if s.coins > c0 then burst s es 8 cx cy 260.0 260.0 0.6 7 else (s, es)
  let (s, es) := if s.deaths > d0 then burst s es 24 cx cy 500.0 500.0 0.8 9 else (s, es)
  let es := particles es
  let (rng, es) := stress s.rng es
  ({ s with rng := rng, shake := s.shake * 0.93, tick := s.tick + 1 }, es)

def st0 : St := {
  px := 0.0, py := 0.0, vx := 0.0, vy := 0.0, level := 0, coins := 0, coins0 := 0, deaths := 0, mode := 0, ground := 0,
  face := 0, shake := 0.0, rng := 2463534242, pnext := 0, tick := 0 }
def ent0 : Ent := { x := 0.0, y := 0.0, vx := 0.0, vy := 0.0, t := 0.0, kind := 0 }

def tk (es : Array Ent) (c r : Int32) : UInt32 :=
  if c < 0 || c >= 80 then 1 else if r < 0 || r >= 18 then 0 else es[(r * 80 + c).toNatClampNeg]!.kind

def enemyNear (s : St) (es : Array Ent) : Bool := Id.run do
  let mut near := false
  for i in [LW * LH : P0] do
    let e := es[i]!
    if e.kind == 5 && e.x > s.px && e.x - s.px < 80.0 && (e.y - s.py).abs < 48.0 then near := true
  return near

def bot (s : St) (es : Array Ent) (climb : Bool) : UInt32 × Bool :=
  let c := ((s.px + 12.0) / T).toInt32
  let r := ((s.py + 29.0) / T).toInt32
  let wall := tk es (c + 1) r == 1
  if s.ground == 1 then
    let e := ((s.px + 2.0) / T).toInt32
    let sp := ((s.px + 30.0) / T).toInt32
    let jump := tk es e (r + 1) != 1 || tk es sp r == 4
      || (tk es (c + 3) (r - 2) == 1 && tk es (c + 2) (r - 2) != 1)
      || enemyNear s es
    let climb := !jump && wall && s.vx == 0.0
    (2 ||| (if jump || climb then 4 else 0), climb)
  else (2 ||| (if (if climb then wall else s.vy < 0.0) then 4 else 0), climb)

def resize (es : Array Ent) (k : Nat) : Array Ent := Id.run do
  let mut r := Array.replicate (S0 + k) ent0
  for i in [0 : min es.size r.size] do
    r := r.set! i es[i]!
  return r

def fnv4 (h : UInt64) (v : UInt32) : UInt64 :=
  let p : UInt64 := 1099511628211
  let h := (h ^^^ (v &&& 255).toUInt64) * p
  let h := (h ^^^ ((v >>> 8) &&& 255).toUInt64) * p
  let h := (h ^^^ ((v >>> 16) &&& 255).toUInt64) * p
  (h ^^^ (v >>> 24).toUInt64) * p

def checksum (es : Array Ent) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for e in es do
    h := fnv4 (fnv4 (fnv4 (fnv4 (fnv4 (fnv4 h e.x.toBits) e.y.toBits) e.vx.toBits) e.vy.toBits) e.t.toBits) e.kind
  return h


def warm (es : Array Ent) (heat : Array Float32) : Array Float32 := Id.run do
  let mut heat := heat
  for i in [0 : min heat.size (es.size - S0)] do
    heat := heat.set! i (heat[i]! * 0.98 + es[S0 + i]!.vy.abs * DT)
  return heat

def countLive (es : Array Ent) : Nat := Id.run do
  let mut n := 0
  for i in [P0 : min es.size S0] do
    if es[i]!.kind != 0 then n := n + 1
  return n

def total (heat : Array Float32) : Float32 := Id.run do
  let mut t : Float32 := 0.0
  for h in heat do t := t + h
  return t

def render (es : Array Ent) (h : UInt64) : UInt64 := Id.run do
  let mut h := h
  for i in [S0 : es.size] do
    let e := es[i]!
    h := fnv4 (fnv4 h e.x.toBits) e.y.toBits
  return h

def now : IO UInt64 := do return (← IO.monoNanosNow).toUInt64

def main (args : List String) : IO UInt32 := do
  let k := args[0]!.toNat!
  let steps := args[1]!.toNat!
  let mut es := resize #[] k
  let mut heat := Array.replicate k (0.0 : Float32)
  let mut s := st0
  let mut climb := false
  let mut live := 0
  let mut energy : Float32 := 0.0
  let mut drawn : UInt64 := 14695981039346656037
  let mut sum : UInt64 := 0
  let mut worst : UInt64 := 0
  let _ ← now
  for _ in [0:steps] do
    let t0 ← now
    let (i, c) := bot s es climb
    climb := c
    let (s', es') := update s i es
    s := s'
    es := es'
    heat := warm es heat
    live := countLive es
    energy := total heat
    drawn := render es drawn
    let t := (← now) - t0
    sum := sum + t
    worst := max worst t
  IO.println s!"fgame balls {k}\nfgame steps {steps}\nfgame checksum {checksum es}\nfgame drawn {drawn}\nfgame live {live}\nfgame energy_bits {energy.toBits}\nfgame level {s.level}\nfgame coins {s.coins}\nfgame deaths {s.deaths}\nfgame px_bits {s.px.toBits}\nfgame rng {s.rng}"
  IO.println s!"fgame time step_ns_avg={sum.toNat / max steps 1} step_ns_worst={worst}"
  return 0

end
