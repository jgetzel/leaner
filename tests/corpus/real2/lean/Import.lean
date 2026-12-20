import Lean.Data.Json
open Lean (Json)

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

structure Decimal where
  negative : Bool
  digits : UInt64
  exp : Int

def digits (s : ByteArray) (i : Nat) (v : UInt64) : Option (UInt64 × Nat) := Id.run do
  let mut v := v
  let mut j := i
  while j < s.size do
    if !isDigit s[j]! then return some (v, j)
    let d := (s[j]! - 48).toUInt64
    if v > (UInt64.ofNat (2 ^ 64 - 1) - d) / 10 then return none
    v := v * 10 + d
    j := j + 1
  return some (v, j)

def field (s : ByteArray) (i lo hi : Nat) : Option (Nat × Nat) := do
  let (v, j) ← digits s i 0
  if j - i < lo || j - i > hi || v > 9999 then none else some (v.toNat, j)

def byte (s : ByteArray) (i : Nat) (x : UInt8) : Option Nat :=
  if i < s.size && s[i]! == x then some (i + 1) else none

def spaces (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mut j := i
  while j < s.size && s[j]! == 32 do j := j + 1
  return if j == i then none else some j

def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

def either (s : ByteArray) (i : Nat) (x y : UInt8) : Bool := i < s.size && (s[i]! == x || s[i]! == y)

def sign (s : ByteArray) (i : Nat) : Bool × Nat :=
  if either s i 45 43 then (s[i]! == 45, i + 1) else (false, i)

def someDigits (s : ByteArray) (i : Nat) (v : UInt64) : Option (UInt64 × Nat) := do
  let (w, j) ← digits s i v
  if j == i then none else some (w, j)

def fraction (s : ByteArray) (i : Nat) (v : UInt64) : Option (UInt64 × Nat × Int) :=
  match byte s i 46 with
  | none => some (v, i, 0)
  | some j => do
    let (w, k) ← someDigits s j v
    if k - j > 10000 then none else some (w, k, -((k - j : Nat) : Int))

def exponent (s : ByteArray) (i : Nat) : Option (Int × Nat) := do
  if !either s i 101 69 then return (0, i)
  let (below, j) := sign s (i + 1)
  let (x, k) ← someDigits s j 0
  if x > 10000 then none
  else if below then some (-(x.toNat : Int), k)
  else some (x.toNat, k)

def decimal (s : ByteArray) : Option Decimal := do
  let (negative, i) := sign s 0
  let (v, i) ← someDigits s i 0
  let (v, i, f) ← fraction s i v
  let (e, i) ← exponent s i
  if i != s.size then none
  some { negative, digits := v, exp := f + e }

def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def monthDays (y m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

def valid (y m d : Nat) : Bool := 1 ≤ y && y ≤ 9999 && 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ monthDays y m

def day (y m d : Nat) : Option Nat := Id.run do
  if !valid y m d then return none
  let p := y - 1
  let mut n := 365 * p + p / 4 - p / 100 + p / 400
  for k in [1:m] do n := n + monthDays y k
  return some (n + d - 1)

def ymd (s : ByteArray) : Option Nat := do
  let (y, i) ← field s 0 4 4
  let i ← byte s i 45
  let (m, i) ← field s i 2 2
  let i ← byte s i 45
  let (d, i) ← field s i 2 2
  if i != s.size then none
  day y m d

def meridiem (s : ByteArray) (i : Nat) : Option Nat :=
  if i ≥ s.size || s.size - i != 2 || lower s[i + 1]! != 109 then none
  else
    let p := lower s[i]!
    if p == 97 then some 0 else if p == 112 then some 12 else none

def clock12 (s : ByteArray) (i : Nat) : Option Nat := do
  let (h, i) ← field s i 1 2
  let i ← byte s i 58
  let (m, i) ← field s i 2 2
  let i ← spaces s i
  let p ← meridiem s i
  if h < 1 || h > 12 || m > 59 then none else some ((h % 12 + p) * 60 + m)

def shown (x : Decimal) : String :=
  let d := toString x.digits
  let body :=
    if x.exp ≥ 0 then d ++ "".pushn '0' x.exp.toNat ++ ".0"
    else
      let k := (-x.exp).toNat
      if d.length > k then (d.take (d.length - k)).toString ++ "." ++ (d.drop (d.length - k)).toString
      else "0." ++ "".pushn '0' (k - d.length) ++ d
  if x.negative then "-" ++ body else body

def positive (x : Decimal) : Option Decimal := if x.digits > 0 && !x.negative then some x else none
def nonNegative (x : Decimal) : Option Decimal := if x.digits == 0 || !x.negative then some x else none

structure Eaten where
  eatenAt : Nat × Nat
  name : String
  qty : Decimal
  unit : String
  unitG : Option Decimal
  kcal : Option Decimal
  proteinG : Option Decimal
  carbsG : Option Decimal
  fatG : Option Decimal
  oneOff : Option Bool
  exported : Option Json

def bounded (f : Decimal → Option α) (k row : String) (x : Decimal) : Except String α :=
  match f x with
  | some y => .ok y
  | none => .error s!"{k} can't be {shown x} ({row})"

abbrev Cols := Array (String × String)

def csvRows (text : String) : Array (Array String) := Id.run do
  let text := if text.startsWith "﻿" then (text.drop 1).toString else text
  let mut rows : Array (Array String) := #[]
  let mut row : Array String := #[]
  let mut cell := ""
  let mut quoted := false
  let mut afterQuote := false
  for c in text.toList do
    if quoted then
      if c == '"' then quoted := false; afterQuote := true
      else cell := cell.push c
    else if c == '"' then
      if afterQuote then cell := cell.push '"'
      quoted := true
      afterQuote := false
    else
      afterQuote := false
      if c == ',' then
        row := row.push cell
        cell := ""
      else if c == '\n' then
        rows := rows.push (row.push cell)
        row := #[]
        cell := ""
      else if c != '\r' then cell := cell.push c
  if !cell.isEmpty || !row.isEmpty then rows := rows.push (row.push cell)
  return rows

def starts (header : Array String) (want : Array String) : Bool :=
  header.size ≥ want.size && (header.zip want).all fun (h, w) => h == w

def zipped (header row : Array String) : Cols := header.zip row

def col (cols : Cols) (k : String) : String :=
  match cols.find? (·.1 == k) with
  | some (_, v) => v.trimAscii.toString
  | none => ""

def exported (pairs : Cols) : Json :=
  Json.mkObj (pairs.filter (!·.2.isEmpty) |>.map (fun (k, v) => (k, Json.str v))).toList

structure Line where
  cols : Cols
  row : String

def Line.col (l : Line) (k : String) : String := _root_.col l.cols k

def Line.number (l : Line) (k : String) : Except String (Option Decimal) :=
  let t := l.col k
  if t.isEmpty then .ok none
  else match decimal t.toUTF8 with
    | some x => .ok (some x)
    | none => .error s!"{k} isn't a number: {t}"

def Line.within (l : Line) (f : Decimal → Option α) (k : String) : Except String (Option α) := do
  match ← l.number k with
  | none => return none
  | some x => return some (← bounded f k l.row x)

def macroFactorEntry (cols : Cols) : Except String Eaten := do
  let l : Line := { cols, row := s!"{col cols "Date"} {col cols "Food Name"}" }
  let eatenAt ← match ymd (l.col "Date").toUTF8, clock12 (l.col "Time").toUTF8 0 with
    | some d, some t => pure (d, t)
    | _, _ => throw s!"Can't read the date and time {l.col "Date"} {l.col "Time"}"
  let qty ← match ← l.number "Serving Qty" with
    | none => throw s!"No Serving Qty on {l.row}"
    | some x => bounded positive "Serving Qty" l.row x
  let unitG ← l.within positive "Serving Weight (g)"
  let kcal ← l.within nonNegative "Calories (kcal)"
  let proteinG ← l.within nonNegative "Protein (g)"
  let carbsG ← l.within nonNegative "Carbs (g)"
  let fatG ← l.within nonNegative "Fat (g)"
  return { eatenAt, name := l.col "Food Name", qty, unit := l.col "Serving Size", unitG, kcal, proteinG, carbsG, fatG,
           oneOff := some (l.col "Food Name" == "Quick Add"), exported := some (exported cols) }

def macroFactorLog (text : String) : Option (Except String (Array Eaten)) := do
  let rows := csvRows text
  let header ← rows[0]?
  if !starts header #["Date", "Time", "Food Name", "Serving Size", "Serving Qty", "Serving Weight (g)"] then none
  some ((rows.extract 1 rows.size).mapM fun r => macroFactorEntry (zipped header r))

def below (n : UInt64) : StateM UInt64 UInt64 :=
  modifyGet fun (s : UInt64) =>
    let s := s * 6364136223846793005 + 1442695040888963407
    ((s >>> 33) % n, s)

def names : Array String := #["Quick Add", "Chicken, grilled", "Crème brûlée", "6\" sub, turkey", "Oats", "Greek yogurt 2%",
  "Banana", "Rice, white, cooked"]
def units : Array String := #["g", "1 cup", "serving", "1 medium (118g)", "oz"]
def numbers : Array String := #["0", "1", "0.5", "2.25", "1e1", "35.5", "100", "12.75", "250", "3.0"]

def cell (s : String) : String :=
  if s.contains ',' || s.contains '"' then "\"" ++ s.replace "\"" "\"\"" ++ "\"" else s

def number : StateM UInt64 String := do
  let k ← below 12
  return if k == 0 then "" else numbers[(k - 1).toNat % 10]!

def pad2 (n : UInt64) : String := if n < 10 then s!"0{n}" else toString n

def exportFile (rows : Nat) : StateM UInt64 String := do
  let mut out := "﻿Date,Time,Food Name,Serving Size,Serving Qty,Serving Weight (g),Calories (kcal),Protein (g),Carbs (g),Fat (g)\n"
  for _ in [0:rows] do
    let bad ← below 2000
    let date := s!"2024-{pad2 (1 + (← below 12))}-{pad2 (1 + (← below 28))}"
    let time ← if bad == 1 then pure "13:05 PM" else do
      pure s!"{1 + (← below 12)}:{pad2 (← below 60)} {if (← below 2) == 0 then "AM" else "PM"}"
    let qty ← if bad == 2 then pure "-1" else if bad == 3 then pure "1,5" else do
      pure #["1", "0.5", "2", "1.25", "3"][(← below 5).toNat]!
    let weight := match ← below 4 with
      | 0 => ""
      | k => #["100", "35.5", "1e2"][(k - 1).toNat]!
    let mut cells := #[date, time, names[(← below 8).toNat]!, units[(← below 5).toNat]!, qty, weight]
    for _ in [0:4] do cells := cells.push (← number)
    out := out ++ ",".intercalate (cells.map cell).toList ++ "\n"
  return out

def fnv1a (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) h

def dec (h : UInt64) : Option Decimal → UInt64
  | none => h * 3
  | some d => fnv1a h (shown d)

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 100
  let mut g : UInt64 := 11
  let mut ok := 0
  let mut failed := 0
  let mut rows := 0
  let mut days := 0
  let mut minutes := 0
  let mut oneOff := 0
  let mut h : UInt64 := 0xcbf29ce484222325
  let mut errs : UInt64 := 0xcbf29ce484222325
  for _ in [0:n] do
    let (text, g') := (exportFile 200).run g
    g := g'
    match macroFactorLog text with
    | none => failed := failed + 1000
    | some (.error e) =>
      failed := failed + 1
      errs := fnv1a errs e
    | some (.ok es) =>
      ok := ok + 1
      for e in es do
        rows := rows + 1
        days := days + e.eatenAt.1
        minutes := minutes + e.eatenAt.2
        if e.oneOff.getD false then oneOff := oneOff + 1
        h := fnv1a h e.name
        h := fnv1a h e.unit
        h := dec h (some e.qty)
        for x in [e.unitG, e.kcal, e.proteinG, e.carbsG, e.fatG] do h := dec h x
        h := fnv1a h (e.exported.get!.compress)
  IO.println s!"exports={n} ok={ok} failed={failed} rows={rows} days={days} minutes={minutes} one_off={oneOff} hash={h} errors={errs}"
