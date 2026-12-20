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

def st0 : St := {
  px := 0.0, py := 0.0, vx := 0.0, vy := 0.0, level := 0, coins := 0, coins0 := 0, deaths := 0, mode := 0, ground := 0,
  face := 0, shake := 0.0, rng := 2463534242, pnext := 0, tick := 0 }
def ent0 : Ent := { x := 0.0, y := 0.0, vx := 0.0, vy := 0.0, t := 0.0, kind := 0 }

structure World where
  s : St := st0
  tiles : Array Ent := #[]
  enemies : Array Ent := #[]
  parts : Array Ent := Array.replicate NP ent0
  balls : Array Ent := #[]
  heat : Array Float32 := #[]
  input : UInt32 := 0
  climb : Bool := false
  live : Nat := 0
  energy : Float32 := 0.0
  drawn : UInt64 := 14695981039346656037

def load (w : World) : World :=
  let rows := levels[w.s.level.toNat]!.map (·.toUTF8)
  let ch (i : Nat) : UInt8 := (rows[i / LW]?.bind (·[i % LW]?)).getD 32
  let x (i : Nat) : Float32 := (i % LW).toFloat32 * T
  let y (i : Nat) : Float32 := (i / LW).toFloat32 * T
  let cells := Array.range (LW * LH)
  let foes := (cells.filterMap fun i =>
    if ch i == 'E'.toUInt8 then some { x := x i + 2.0, y := y i + 4.0, vx := -60.0, vy := 0.0, t := 0.0, kind := 5 : Ent } else none).extract 0 NE
  let s := { w.s with vx := 0.0, vy := 0.0, mode := 1, ground := 0 }
  { w with
    tiles := cells.map fun i => { x := x i, y := y i, vx := 0.0, vy := 0.0, t := 0.0, kind := kindOf (ch i) }
    enemies := foes ++ Array.replicate (NE - foes.size) ent0
    s := match cells.find? (ch · == 'P'.toUInt8) with
      | some i => { s with px := x i + 4.0, py := y i + 2.0 }
      | none => s }

def tileIx (x y : Float32) : Nat := (y / T).toUInt32.toNat * LW + (x / T).toUInt32.toNat

def tileAt (tiles : Array Ent) (x y : Float32) : UInt32 :=
  if x < 0.0 || x >= LW.toFloat32 * T then 1
  else if y < 0.0 then 0
  else (tiles[tileIx x y]?.map (·.kind)).getD 0

def solid (tiles : Array Ent) (x y : Float32) : Bool := tileAt tiles x y == 1

def tileLeft (v : Float32) : Float32 := (v / T).floor * T

def moveX (tiles : Array Ent) (s : St) : St :=
  let nx := s.px + s.vx * DT
  let y1 := s.py + PH - 0.01
  if s.vx > 0.0 && (solid tiles (nx + PW) s.py || solid tiles (nx + PW) y1) then
    { s with px := tileLeft (nx + PW) - PW, vx := 0.0 }
  else if s.vx < 0.0 && (solid tiles nx s.py || solid tiles nx y1) then
    { s with px := tileLeft nx + T, vx := 0.0 }
  else { s with px := nx }

def moveY (tiles : Array Ent) (s : St) : St :=
  let ny := s.py + s.vy * DT
  let x1 := s.px + PW - 0.01
  if s.vy >= 0.0 && (solid tiles s.px (ny + PH) || solid tiles x1 (ny + PH)) then
    { s with py := tileLeft (ny + PH) - PH, vy := 0.0, ground := 1 }
  else if s.vy < 0.0 && (solid tiles s.px ny || solid tiles x1 ny) then
    { s with py := tileLeft ny + T, vy := 0.0, ground := 0 }
  else { s with py := ny, ground := 0 }

def die (s : St) : St := { s with deaths := s.deaths + 1, coins := s.coins0, mode := 0, shake := 12.0 }

def burst (w : World) (n : Nat) (x y spd up life : Float32) (kind : UInt32) : World :=
  (List.range n).foldl (fun w _ =>
    let r1 := rnd w.s.rng
    let r := rnd r1
    { w with
      parts := w.parts.set! (w.s.pnext.toNat % NP)
        { x := x, y := y, vx := (unit r1 - 0.5) * spd, vy := -(unit r) * up, t := life * (0.5 + 0.5 * unit r1), kind := kind }
      s := { w.s with rng := r, pnext := w.s.pnext + 1 } }) w

def touch (w : World) (x y : Float32) : World :=
  let s := w.s
  let k := tileAt w.tiles x y
  if k == 2 then { w with s := { s with coins := s.coins + 1 }, tiles := w.tiles.modify (tileIx x y) ({ · with kind := 0 }) }
  else if k == 3 && s.mode == 1 then
    let l := s.level + 1
    { w with s := { s with level := l, coins0 := s.coins, mode := if l.toNat < levels.size then 0 else 2 } }
  else if k == 4 && s.mode == 1 then { w with s := die s }
  else w

def patrol (tiles : Array Ent) (e : Ent) : Ent :=
  if e.kind != 5 then e else
  let nx := e.x + e.vx * DT
  let ahead := if e.vx > 0.0 then nx + ES else nx
  if solid tiles ahead (e.y + 14.0) || !solid tiles ahead (e.y + ES + 2.0) then { e with vx := -e.vx } else { e with x := nx }

def contact (s : St) (e : Ent) : Option Bool :=
  if e.kind == 5 && s.px < e.x + ES && e.x < s.px + PW && s.py < e.y + ES && e.y < s.py + PH then
    some (s.vy > 0.0 && s.py + PH - e.y < 16.0)
  else none

def enemies (w : World) : World :=
  let w := { w with enemies := w.enemies.map (patrol w.tiles) }
  (List.range w.enemies.size).foldl (fun w i =>
    let e := w.enemies[i]!
    match contact w.s e with
    | some true =>
      burst { w with enemies := w.enemies.set! i { e with kind := 0 }, s := { w.s with vy := -400.0, shake := 6.0 } }
        12 (e.x + 14.0) (e.y + 14.0) 400.0 300.0 0.6 9
    | some false => if w.s.mode == 1 then { w with s := die w.s } else w
    | none => w) w

def rules (w : World) : World :=
  let s := w.s
  let input := w.input
  if input &&& 8 != 0 then load { w with s := { s with level := 0, coins := 0, coins0 := 0, deaths := 0 } }
  else if s.mode == 0 then load w
  else if s.mode == 2 then { w with s := { s with vx := 0.0, vy := 0.0 } }
  else
    let vx : Float32 := (if input &&& 2 != 0 then 220.0 else 0.0) - (if input &&& 1 != 0 then 220.0 else 0.0)
    let jump := input &&& 4 != 0
    let jumped := jump && s.ground == 1
    let vy := if jumped then -620.0
      else if !jump && s.vy < -200.0 then -200.0
      else min 900.0 (s.vy + 1800.0 * DT)
    let face := if vx < 0.0 then 1 else if vx > 0.0 then 0 else s.face
    let s1 := moveY w.tiles (moveX w.tiles { s with vx := vx, vy := vy, face := face })
    if s1.py > LH.toFloat32 * T then { w with s := die s1 } else
    let w := { w with s := s1 }
    let w := if jumped || (s.ground == 0 && s1.ground == 1 && vy > 300.0)
      then burst w 5 (s1.px + PW * 0.5) (s1.py + PH - 2.0) 160.0 70.0 0.35 6 else w
    let w := touch w (w.s.px + 2.0) (w.s.py + 2.0)
    let w := touch w (w.s.px + PW - 2.0) (w.s.py + 2.0)
    let w := touch w (w.s.px + 6.0) (w.s.py + PH - 4.0)
    let w := touch w (w.s.px + PW - 6.0) (w.s.py + PH - 4.0)
    enemies w

def particles (w : World) : World :=
  { w with parts := w.parts.map fun e =>
      if e.kind == 0 then e else
      let t := e.t - DT
      if t <= 0.0 then { e with kind := 0 }
      else { e with x := e.x + e.vx * DT, y := e.y + e.vy * DT, vy := e.vy + 500.0 * DT, t := t } }

def spawnBall (r : UInt32) : Ent :=
  let r1 := rnd r
  let r2 := rnd r1
  { x := unit r * (LW.toFloat32 * T - BS), y := unit r1 * 160.0, vx := (unit r2 - 0.5) * 240.0, vy := 0.0, t := unit (rnd r2), kind := 8 }

def ball (tiles : Array Ent) (e : Ent) (r : UInt32) : Ent :=
  let vy := min 900.0 (e.vy + 900.0 * DT)
  let nx := e.x + e.vx * DT
  let hitx := solid tiles (if e.vx > 0.0 then nx + BS else nx) (e.y + BS * 0.5)
  let x := if hitx then e.x else nx
  let vx := if hitx then -e.vx else e.vx
  let ny := e.y + vy * DT
  if ny > LH.toFloat32 * T then { spawnBall r with t := e.t }
  else if vy > 0.0 && solid tiles (x + BS * 0.5) (ny + BS) then
    { e with x := x, y := tileLeft (ny + BS) - BS, vx := vx, vy := -(250.0 + unit r * 350.0) }
  else if vy < 0.0 && solid tiles (x + BS * 0.5) ny then { e with x := x, vx := vx, vy := 0.0 }
  else { e with x := x, y := ny, vx := vx, vy := vy }

def roll : StateM UInt32 UInt32 := modifyGet fun r => let r := rnd r; (r, r)

def stress (w : World) : World :=
  let (balls, rng) := (w.balls.mapM (m := StateM UInt32) fun e => do
    let r ← roll
    return if e.kind == 8 then ball w.tiles e r else spawnBall r).run w.s.rng
  { w with balls := balls, s := { w.s with rng := rng } }

def warm (w : World) : World :=
  { w with heat := Array.zipWith (fun h e => h * 0.98 + e.vy.abs * DT) w.heat w.balls }

def stats (w : World) : World :=
  { w with live := (w.parts.filter (·.kind != 0)).size, energy := w.heat.foldl (· + ·) 0.0 }

def fnv4 (h : UInt64) (v : UInt32) : UInt64 :=
  let p : UInt64 := 1099511628211
  let h := (h ^^^ (v &&& 255).toUInt64) * p
  let h := (h ^^^ ((v >>> 8) &&& 255).toUInt64) * p
  let h := (h ^^^ ((v >>> 16) &&& 255).toUInt64) * p
  (h ^^^ (v >>> 24).toUInt64) * p

def render (w : World) : World :=
  { w with drawn := w.balls.foldl (fun h e => fnv4 (fnv4 h e.x.toBits) e.y.toBits) w.drawn }

def tk (tiles : Array Ent) (c r : Int32) : UInt32 :=
  if c < 0 || c >= 80 then 1 else if r < 0 then 0 else (tiles[(r * 80 + c).toNatClampNeg]?.map (·.kind)).getD 0

def think (w : World) : World :=
  let s := w.s
  let tk := tk w.tiles
  let c := ((s.px + 12.0) / T).toInt32
  let r := ((s.py + 29.0) / T).toInt32
  let wall := tk (c + 1) r == 1
  if s.ground == 1 then
    let e := ((s.px + 2.0) / T).toInt32
    let sp := ((s.px + 30.0) / T).toInt32
    let near := w.enemies.find? fun e => e.kind == 5 && e.x > s.px && e.x - s.px < 80.0 && (e.y - s.py).abs < 48.0
    let jump := tk e (r + 1) != 1 || tk sp r == 4
      || (tk (c + 3) (r - 2) == 1 && tk (c + 2) (r - 2) != 1)
      || near.isSome
    let climb := !jump && wall && s.vx == 0.0
    { w with input := 2 ||| (if jump || climb then 4 else 0), climb := climb }
  else { w with input := 2 ||| (if (if w.climb then wall else s.vy < 0.0) then 4 else 0) }

def systems : List (World → World) := [particles, stress, warm, stats, render]

def frame : StateM World Unit := do
  modify think
  let s0 := (← get).s
  modify rules
  let s := (← get).s
  let cx := s.px + PW * 0.5
  let cy := s.py + PH * 0.5
  if s.coins > s0.coins then modify (burst · 8 cx cy 260.0 260.0 0.6 7)
  if s.deaths > s0.deaths then modify (burst · 24 cx cy 500.0 500.0 0.8 9)
  modify fun w => systems.foldl (fun w sys => sys w) w
  modify fun w => { w with s := { w.s with shake := w.s.shake * 0.93, tick := w.s.tick + 1 } }

def resize (w : World) (k : Nat) : World :=
  { w with
    balls := w.balls.shrink k ++ Array.replicate (k - w.balls.size) ent0
    heat := w.heat.shrink k ++ Array.replicate (k - w.heat.size) 0.0 }

def checksum (w : World) : UInt64 :=
  [w.tiles, w.enemies, w.parts, w.balls].foldl (fun h es => es.foldl (fun h e =>
    fnv4 (fnv4 (fnv4 (fnv4 (fnv4 (fnv4 h e.x.toBits) e.y.toBits) e.vx.toBits) e.vy.toBits) e.t.toBits) e.kind) h) 14695981039346656037

def now : IO UInt64 := do return (← IO.monoNanosNow).toUInt64

structure Host where
  w : World
  sum : UInt64 := 0
  worst : UInt64 := 0

def step (h : Host) : IO Host := do
  let t0 ← now
  let w := (frame.run h.w).2
  let t := (← now) - t0
  return { h with w := w, sum := h.sum + t, worst := max h.worst t }

def main (args : List String) : IO UInt32 := do
  let k := args[0]!.toNat!
  let steps := args[1]!.toNat!
  let mut h : Host := { w := resize { tiles := Array.replicate (LW * LH) ent0, enemies := Array.replicate NE ent0 } k }
  let _ ← now
  while h.w.s.tick.toNat < steps do
    h ← step h
  let w := h.w
  let s := w.s
  IO.println s!"fgame balls {k}\nfgame steps {steps}\nfgame checksum {checksum w}\nfgame drawn {w.drawn}\nfgame live {w.live}\nfgame energy_bits {w.energy.toBits}\nfgame level {s.level}\nfgame coins {s.coins}\nfgame deaths {s.deaths}\nfgame px_bits {s.px.toBits}\nfgame rng {s.rng}"
  IO.println s!"fgame time step_ns_avg={h.sum.toNat / max steps 1} step_ns_worst={h.worst}"
  return 0

end
