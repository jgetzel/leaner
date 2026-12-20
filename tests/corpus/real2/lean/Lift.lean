def epley (g n : Nat) : Option Nat :=
  if n < 1 || n > 10 then none
  else if n == 1 then some g
  else some ((g * (30 + n) + 15) / 30)

def perUnit (lb : Bool) : Nat := if lb then 45359237 else 100000000

def tenths (lb : Bool) (g : Nat) : Nat :=
  let u := perUnit lb
  (2 * g * 1000000 + u) / (2 * u)

def hundredths (lb : Bool) (g : Nat) : Nat :=
  let u := perUnit lb
  (2 * g * 10000000 + u) / (2 * u)

def grams (lb : Bool) (h : Nat) : Nat := (2 * h * perUnit lb + 10000000) / 20000000

def above (lb : Bool) (gs : Array Nat) (a : Nat) : Nat :=
  gs.foldl (fun s g => let b := tenths lb g; if b > a && (s == 0 || b < s) then b else s) 0

def leastJump (lb : Bool) (gs : Array Nat) (least : Nat) : Nat :=
  gs.foldl (init := 0) fun best g =>
    let a := tenths lb g
    let s := above lb gs a
    if s != 0 && s - a ≥ least && (best == 0 || s - a < best) then s - a else best

def heaviest (gs : Array Nat) : Nat := gs.foldl max 0

def step (lb : Bool) (gs : Array Nat) : Nat × Bool :=
  let least := if lb then 25 else 10
  let j := leastJump lb gs least
  if j != 0 then (j * 10, true)
  else
    let light := gs.size > 0 && heaviest gs * 100000 < 50 * 45359237
    let full := if lb then 500 else 250
    (if light then full / 2 else full, false)

structure Set where
  g : Nat
  r : Nat

def top (sets : Array Set) (from_ : Nat) : Option Nat :=
  if from_ ≥ sets.size then none else some ((sets.extract from_ sets.size).foldl (fun m s => max m s.g) 0)

def lastN (len n : Nat) : Nat := if n < len then len - n else 0

def near (g t : Nat) : Bool := 100 * g ≥ 95 * t

structure Tally where
  at_ : Nat := 0
  most : Nat := 0
  fewest : Nat := 0
  reached : Nat := 0
  cap : Nat := 0

def tallyOne (x : Tally) (s : Set) (t hi : Nat) : Tally :=
  if near s.g t then
    { at_ := x.at_ + 1,
      most := if x.at_ == 0 || s.r > x.most then s.r else x.most,
      fewest := if x.at_ == 0 || s.r < x.fewest then s.r else x.fewest,
      reached := if s.r ≥ hi then x.reached + 1 else x.reached,
      cap := if s.g == t && s.r > x.cap then s.r else x.cap }
  else x

def tally (sets : Array Set) (from_ t hi : Nat) : Tally :=
  (sets.extract from_ sets.size).foldl (tallyOne · · t hi) {}

def pastOne (m : Nat) (s : Set) (g : Nat) : Nat :=
  let apart := if s.g > g then s.g - g else g - s.g
  if s.r > 0 && apart < 300 && (m == 0 || s.r + 1 < m) then s.r + 1 else m

def pastFewestNear (sets : Array Set) (g : Nat) : Nat := sets.foldl (pastOne · · g) 0

def clamp (x lo hi : Nat) : Nat := max (min x hi) lo

def eachOne (s : Set) (t : Nat) (plus : Bool) (other lo cap : Nat) : Nat :=
  clamp (if near s.g t then (if plus then s.r + 1 else s.r) else other) lo cap

def each (sets : Array Set) (from_ t n : Nat) (plus : Bool) (other lo cap : Nat) : Array Nat :=
  let out := ((sets.extract from_ sets.size).extract 0 n).map (eachOne · t plus other lo cap)
  out ++ Array.replicate (n - out.size) (clamp other lo cap)

inductive Kind | again | add | holding | pastRange
  deriving BEq

def Kind.index : Kind → Nat
  | .again => 0 | .add => 1 | .holding => 2 | .pastRange => 3

structure Plan where
  kind : Kind
  reps : Array Nat
  reached : Nat
  lighter : Nat
  missing : Nat
  most : Nat
  top : Nat

def holdFrom : Int := 14

def kindOf (n hi : Nat) (off : Int) (work : Nat) (x : Tally) : Kind :=
  if x.most > hi + 3 then .pastRange
  else if off ≥ holdFrom then .holding
  else if work ≥ n && x.reached == work then .add
  else .again

def startOf (m lo hi : Nat) : Nat := if m == 0 then lo else clamp m lo hi

def repsOf (kind : Kind) (sets later : Array Set) (from_ t n lo hi stepG : Nat) (x : Tally) : Array Nat :=
  match kind with
  | .pastRange => #[]
  | .holding => each sets from_ t n false x.fewest 1 (if x.cap == 0 then x.most else x.cap)
  | .add =>
    let start := startOf (pastFewestNear later (t + stepG)) lo hi
    each #[] 0 t n false start 0 start
  | .again => each sets from_ t n true (x.fewest + 1) 0 hi

def plan (n lo hi stepG : Nat) (off : Int) (sets later : Array Set) : Option Plan := do
  let n := max n 1
  let from_ := lastN sets.size n
  let t ← top sets from_
  let x := tally sets from_ t hi
  let work := sets.size - from_
  let kind := kindOf n hi off work x
  let reps := repsOf kind sets later from_ t n lo hi stepG x
  return { kind, reps, reached := x.reached, lighter := work - x.at_, missing := n - work, most := x.most, top := t }

def below (n : UInt64) : StateM UInt64 UInt64 :=
  modifyGet fun (s : UInt64) =>
    let s := s * 6364136223846793005 + 1442695040888963407
    ((s >>> 33) % n, s)

def mkSet : StateM UInt64 Set := do
  let g := 20000 + (← below 80).toNat * 1250
  return { g, r := (← below 13).toNat }

def run (n : Nat) : StateM UInt64 String := do
  let mut steps := 0
  let mut seen := 0
  let mut planned := 0
  let mut reps := 0
  let mut est := 0
  let mut units := 0
  let mut kinds := #[0, 0, 0, 0]
  let mut parts := #[0, 0, 0, 0, 0]
  for _ in [0:n] do
    let lb := (← below 2) == 0
    let mut sets := #[]
    for _ in [0:(1 + (← below 6)).toNat] do sets := sets.push (← mkSet)
    let mut later := #[]
    for _ in [0:(← below 4).toNat] do later := later.push (← mkSet)
    let mut gs := #[]
    for _ in [0:(1 + (← below 10)).toNat] do gs := gs.push (20000 + (← below 80).toNat * 1250)
    let (st, s) := step lb gs
    steps := steps + st
    if s then seen := seen + 1
    let lines := 3 + (← below 3).toNat
    let lo := 5 + (← below 4).toNat
    let hi := lo + 2 + (← below 4).toNat
    let off : Int := (← below 30).toNat
    if let some p := plan lines lo hi (grams lb st) off sets later then
      planned := planned + 1
      kinds := kinds.modify p.kind.index (· + 1)
      reps := reps + p.reps.foldl (· + ·) 0
      parts := #[parts[0]! + p.reached, parts[1]! + p.lighter, parts[2]! + p.missing, parts[3]! + p.most, parts[4]! + p.top]
    for x in sets do
      est := est + (epley x.g x.r).getD 0
      units := units + tenths lb x.g + hundredths lb x.g
  return s!"lifts={n} steps={steps} seen={seen} planned={planned} kinds={kinds[0]!},{kinds[1]!},{kinds[2]!},{kinds[3]!} reps={reps} reached={parts[0]!} lighter={parts[1]!} missing={parts[2]!} most={parts[3]!} top={parts[4]!} est={est} units={units}"

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  IO.println ((run n).run' 3)
