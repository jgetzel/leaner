inductive Goal | lose | maintain | gain
inductive Training | lifting | cardio | both | neither
inductive Experience | beginner | intermediate | experienced
inductive Mark | complete | part
inductive Sex | male | female
  deriving BEq

def bulkCeiling : Option Experience → Nat
  | some .beginner => 800
  | some .intermediate => 575
  | some .experienced => 350
  | none => 500

def kcalPerKg : Float := 7700.0
def window : Int := 28
def halfLife : Float := 14.0
def hallKcal : Float := 24.0
def driftKcal : Float := 15.0
def waterKg : Float := 0.05
def unknownKcal : Float := 600.0

def hmin (a b : Float) : Float := if a ≤ b then a else b
def hmax (a b : Float) : Float := if a ≤ b then b else a

def review (m : Option Mark) (kcal : Option Float) (n unknown : Int) (typical : Option Float) : Bool :=
  let under := match kcal, typical with
    | some k, some t => k < t * 2.0 / 3.0
    | _, _ => false
  (match m with | some .part => true | _ => false) || (n > 0 && (unknown > 0 || under))

def countedKcal (typical : Option Float) (m : Option Mark) (k : Option Float) (n unknown : Int) : Option Float :=
  match m with
  | some .part => none
  | some .complete => if unknown == 0 then some (k.getD 0.0) else none
  | none => if unknown == 0 && n > 0 && !review none k n 0 typical then k else none

def median (xs : Array Float) : Option Float :=
  let ys := xs.qsort (· < ·)
  let l := ys.size
  if l == 0 then none
  else match ys[(l - 1) / 2]?, ys[l / 2]? with
    | some a, some b => some ((a + b) / 2.0)
    | _, _ => none

def typicalOn (start : Int) (typical : Option Float) (logs : Array (Int × Float)) (d : Int) : Option Float := Id.run do
  if d ≥ start then return typical
  let mut near := #[]
  for (d1, k) in logs do
    if (d - d1).natAbs ≤ 14 then near := near.push k
  return median near

def age (today d : Int) : Float := Float.pow 0.5 (Float.ofInt (today - d) / halfLife)

def recent (today : Int) (xs : Array (Int × Float)) : Float := Id.run do
  let mut num := 0.0
  let mut den := 0.0
  for (d, x) in xs do num := num + age today d * x
  for (d, _) in xs do den := den + age today d
  return num / den

structure Belief where
  w : Float
  e : Float
  p00 : Float
  p01 : Float
  p11 : Float

def noise (z : Float) : Float :=
  let t := 0.006 * z
  t * t

def weighStep (restart : Bool) (z : Float) (s : Belief) : Belief :=
  if restart then { s with w := z, p00 := noise z, p01 := 0.0 }
  else
    let sv := s.p00 + noise z
    let b := 3.0 * sv.sqrt
    let y := hmax (-b) (hmin b (z - s.w))
    let k0 := s.p00 / sv
    let k1 := s.p01 / sv
    ⟨s.w + k0 * y, s.e + k1 * y, (1.0 - k0) * s.p00, (1.0 - k0) * s.p01, s.p11 - k1 * s.p01⟩

def ateStep (k v : Float) (s : Belief) : Belief :=
  let a := -(1.0 / kcalPerKg)
  let b := 1.0 + hallKcal * a
  ⟨s.w + (k - s.e) / kcalPerKg,
   s.e + hallKcal * (k - s.e) / kcalPerKg,
   s.p00 + 2.0 * a * s.p01 + a * a * s.p11 + waterKg * waterKg + v,
   b * (s.p01 + a * s.p11) + hallKcal * v,
   b * b * s.p11 + driftKcal * driftKcal + hallKcal * hallKcal * v⟩

def unloggedStep (v : Float) (s : Belief) : Belief :=
  { s with p00 := s.p00 + waterKg * waterKg + v, p11 := s.p11 + driftKcal * driftKcal }

inductive Refused | noLoggedDay | fewWeighIns

def expenditure (e0 sd : Float) (today : Int) (intake ws : Array (Int × Float)) : Except Refused (Float × Float) := do
  let since := today - window
  let eaten := intake.filter (·.1 ≥ since)
  let weighed := (ws.filter (·.1 ≥ since)).size
  if eaten.isEmpty then throw .noLoggedDay
  if weighed < 2 then throw .fewWeighIns
  let spread :=
    if eaten.size < 7 then unknownKcal
    else
      let n := eaten.size.toFloat
      let m := eaten.foldl (fun s (_, k) => s + k) 0.0 / n
      Float.sqrt (eaten.foldl (fun s (_, k) => s + (k - m) * (k - m)) 0.0 / n)
  let unknown := (spread / kcalPerKg) * (spread / kcalPerKg)
  let some (d0, z0) := ws[0]? | throw .fewWeighIns
  let mut s : Belief := ⟨z0, e0, 0.0, 0.0, sd * sd⟩
  let mut seen := d0 - (window + 1)
  let mut wi := 0
  let mut lo := 0
  let mut hi := 0
  let mut d := d0
  repeat
    while wi < ws.size && ws[wi]!.1 < d do wi := wi + 1
    if h : wi < ws.size then
      let (dw, z) := ws[wi]
      if dw == d then
        s := weighStep (d - seen > window) z s
        seen := d
    if d ≥ today then break
    while lo < intake.size && intake[lo]!.1 < d - 14 do lo := lo + 1
    while hi < intake.size && intake[hi]!.1 ≤ d + 14 do hi := hi + 1
    let mut sum := 0.0
    let mut n := 0
    let mut own := none
    for (dl, k) in intake[lo:hi] do
      sum := sum + k
      n := n + 1
      if dl == d then own := some k
    s := match own with
      | some k => ateStep k 0.0 s
      | none => if n == 0 then unloggedStep unknown s else ateStep (sum / n.toFloat) unknown s
    d := d + 1
  let spent := s.e
  return (spent, (recent today eaten - spent) / kcalPerKg)

def firstGuess (sex : Option Sex) (born : Option Int) (cm : Option Float) (training : Option Training) (d : Int) (kg : Float) :
    Float × Float :=
  match sex, born, cm with
  | some s, some born, some cm =>
    let age := Float.ofInt (d - born) / 365.25
    let rmr := 10.0 * kg + 6.25 * cm - 5.0 * age + (if s == .male then 5.0 else -161.0)
    let level := match training with
      | some .neither => 1.45
      | some .both => 1.7
      | _ => 1.55
    let e := rmr * level
    (e, 0.15 * e)
  | _, _, _ => (32.0 * kg, 0.25 * 32.0 * kg)

def roundAway (x : Float) : Int :=
  let r := (x.abs + 0.5 + 1e-9).floor.toInt64.toInt
  if x < 0.0 then -r else r

inductive NoTargets | noRate | noProtein | noFat | nothingToEat

def NoTargets.index : NoTargets → Nat
  | .noRate => 0 | .noProtein => 1 | .noFat => 2 | .nothingToEat => 3

def targetsFor (g : Goal) (rate prot fatPct : Option Float) (floor : Option Int) (kg e : Float) :
    Except NoTargets (Int × Int × Int × Int) := do
  let change ← match g, rate with
    | .maintain, _ => pure 0.0
    | _, none => throw .noRate
    | .lose, some r => pure (-(r * kcalPerKg / 7.0))
    | .gain, some r => pure (r * kcalPerKg / 7.0)
  let some perKg := prot | throw .noProtein
  let some f := fatPct | throw .noFat
  let k := roundAway (e + change)
  let kcal := match floor with
    | some fl => if fl > k then fl else k
    | none => k
  if kcal ≤ 0 then throw .nothingToEat
  let p := roundAway (perKg * kg)
  let left := kcal - p * 4
  let fat := roundAway (hmin (Float.ofInt kcal * f / 100.0) (Float.ofInt (max left 0)) / 9.0)
  let carbs := max (roundAway (Float.ofInt (left - fat * 9) / 4.0)) 0
  return (kcal, p, carbs, fat)

def leanBf (sex : Option Sex) (bf : Float) : Float :=
  bf - (if sex == some .female then 8.0 else 0.0)

def cutCeiling (sex : Option Sex) (bf : Option Float) : Float :=
  match sex, bf with
  | some _, some bf =>
    let lean := leanBf sex bf
    if lean ≥ 20.0 then 1.0 else if lean ≥ 15.0 then 0.7 else 0.5
  | _, _ => 1.0

def pace : Array (Float × Float) := #[(10.0, 0.4), (15.0, 0.5), (20.0, 0.7), (25.0, 0.9)]

def paceByBodyFat (sex : Option Sex) (bf : Option Float) : Float := Id.run do
  let some bf := bf | return 0.7
  let lean := leanBf sex bf
  let mut last := (0.0, 0.0)
  for h : i in [0:pace.size] do
    let (x1, y1) := pace[i]
    if i > 0 then
      let (x0, y0) := last
      if lean ≤ x0 then return y0
      if lean < x1 then return y0 + (y1 - y0) * (lean - x0) / (x1 - x0)
    last := (x1, y1)
  return last.2

def easedRate (sex : Option Sex) (rate start now : Option Float) : Float :=
  let p := paceByBodyFat sex now
  match rate with
  | some r => r * p / paceByBodyFat sex start
  | none => p

def eased (sex : Option Sex) (rate start now : Option Float) : Float :=
  if start.isSome && now.isSome then easedRate sex rate start now
  else match rate with
    | some r => r
    | none => paceByBodyFat sex none

def warnings (g : Goal) (training : Option Training) (experience : Option Experience) (pct bf : Option Float)
    (sex : Option Sex) (e : Float) (kcal carbs fat : Int) : UInt8 :=
  let fastCut := (match g with | .lose => true | _ => false) && pct.any (· > cutCeiling sex bf)
  let deep := (match training with | some .lifting | some .both => true | _ => false) && e - Float.ofInt kcal > 500.0
  let fastBulk := (match g with | .gain => true | _ => false) && pct.any (· > (bulkCeiling experience).toFloat / 1000.0)
  let lowFat := decide (fat * 9 * 5 < kcal)
  fastCut.toUInt8 ||| deep.toUInt8 <<< 1 ||| fastBulk.toUInt8 <<< 2 ||| lowFat.toUInt8 <<< 3 ||| (carbs == 0).toUInt8 <<< 4

def below (n : UInt64) : StateM UInt64 UInt64 :=
  modifyGet fun (s : UInt64) =>
    let s := s * 6364136223846793005 + 1442695040888963407
    ((s >>> 33) % n, s)

structure Person where
  sex : Option Sex
  born : Option Int
  cm : Option Float
  training : Option Training
  experience : Option Experience
  goal : Goal
  rate : Option Float
  prot : Option Float
  fat : Option Float
  floor : Option Int
  bfStart : Option Float
  bfNow : Option Float
  typical : Option Float
  start : Int

def opt (p : UInt64) (x : StateM UInt64 α) : StateM UInt64 (Option α) := do
  if (← below p) == 0 then return none else return some (← x)

def person (d0 : Int) : StateM UInt64 Person := do
  let sex := match ← below 3 with | 0 => none | 1 => some .male | _ => some .female
  let born ← opt 4 do return d0 - 365 * (20 + (← below 40).toNat)
  let cm ← opt 4 do return 150.0 + (← below 50).toFloat
  let training := match ← below 5 with
    | 0 => none | 1 => some .lifting | 2 => some .cardio | 3 => some .both | _ => some .neither
  let experience := match ← below 4 with
    | 0 => none | 1 => some .beginner | 2 => some .intermediate | _ => some .experienced
  let goal := match ← below 3 with | 0 => .lose | 1 => .maintain | _ => .gain
  let rate ← opt 10 do return (2 + (← below 8)).toFloat / 8.0
  let prot ← opt 20 do return (16 + (← below 10)).toFloat / 10.0
  let fat ← opt 20 do return 25.0 + (← below 15).toFloat
  let floor ← opt 2 do return (1200 + (← below 400).toNat : Int)
  let bfStart ← opt 3 do return 12.0 + (← below 20).toFloat
  let bfNow ← bfStart.mapM fun b => return b - (← below 4).toFloat
  let typical ← opt 5 do return 1800.0 + (← below 800).toFloat
  let start := d0 + (← below 60).toNat
  return { sex, born, cm, training, experience, goal, rate, prot, fat, floor, bfStart, bfNow, typical, start }

structure Logged where
  day : Int
  kcal : Float
  mark : Option Mark
  n : Int
  unknown : Int

def days : Int := 150
def asked : Int := 30

structure Totals where
  answered : Nat := 0
  noLoggedDay : Nat := 0
  fewWeighIns : Nat := 0
  noTargets : Array Nat := #[0, 0, 0, 0]
  sum : Int := 0
  warn : Nat := 0
  bits : UInt64 := 0

def one (t : Totals) : StateM UInt64 Totals := do
  let mut t := t
  let d0 : Int := 700000 + (← below 1000).toNat
  let p ← person d0
  let mut logged : Array Logged := #[]
  let mut logs : Array (Int × Float) := #[]
  let mut ws : Array (Int × Float) := #[]
  let mut w := 55.0 + (← below 50).toFloat
  for i in [0:days.toNat] do
    let d := d0 + i
    if (← below 10) < 8 then
      let kcal := 1200.0 + (← below 2000).toFloat
      let mark := match ← below 20 with | 0 => some .part | 1 => some .complete | _ => none
      let n : Int := 1 + (← below 6).toNat
      let unknown : Int := if (← below 25) == 0 then 1 else 0
      logged := logged.push { day := d, kcal, mark, n, unknown }
      logs := logs.push (d, kcal)
    if (← below 10) < 6 then
      w := w + ((← below 201).toFloat - 100.0) / 200.0
      ws := ws.push (d, w)
  let mut intake : Array (Int × Float) := #[]
  for l in logged do
    let typical := typicalOn p.start p.typical logs l.day
    if let some k := countedKcal typical l.mark (some l.kcal) l.n l.unknown then
      intake := intake.push (l.day, k)
  for i in [0:asked.toNat] do
    let today := d0 + days - asked + i
    let eaten := intake.filter (·.1 ≤ today)
    let weighed := ws.filter (·.1 ≤ today)
    let kg := match weighed.back? with | some (_, z) => z | none => 70.0
    let (e0, sd) := firstGuess p.sex p.born p.cm p.training today kg
    match expenditure e0 sd today eaten weighed with
    | .error .noLoggedDay => t := { t with noLoggedDay := t.noLoggedDay + 1 }
    | .error .fewWeighIns => t := { t with fewWeighIns := t.fewWeighIns + 1 }
    | .ok (spent, pace) =>
      t := { t with answered := t.answered + 1, bits := t.bits * 31 + (spent.toBits ^^^ pace.toBits) }
      let pct := match p.goal with
        | .lose => some (eased p.sex p.rate p.bfStart p.bfNow)
        | _ => p.rate
      let rateKg := pct.map (· * kg / 100.0)
      let lean := kg * (1.0 - p.bfNow.getD 20.0 / 100.0)
      match targetsFor p.goal rateKg p.prot p.fat p.floor lean spent with
      | .ok (kcal, prot, carbs, fat) =>
        t := { t with sum := t.sum + kcal + prot + carbs + fat,
                      warn := t.warn + (warnings p.goal p.training p.experience pct p.bfNow p.sex spent kcal carbs fat).toNat }
      | .error e => t := { t with noTargets := t.noTargets.modify e.index (· + 1) }
  return t

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let mut t : Totals := {}
  let mut g : UInt64 := 42
  for _ in [0:n] do
    let (t', g') := (one t).run g
    t := t'
    g := g'
  IO.println s!"people={n} answered={t.answered} no_logged_day={t.noLoggedDay} few_weigh_ins={t.fewWeighIns} no_targets={t.noTargets[0]!},{t.noTargets[1]!},{t.noTargets[2]!},{t.noTargets[3]!} sum={t.sum} warn={t.warn} bits={t.bits}"
