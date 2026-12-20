import Lean.Data.Json
open Lean (Json ToJson FromJson toJson fromJson?)

structure Answer where
  url : String
  status : Nat
  body : Json
  reads : Option (Array String)
  hash : Option String
  deriving ToJson, FromJson, Inhabited

structure Changes where
  applied : Array String
  seqs : Array Int
  cursor : Int
  answers : Array Answer
  deriving ToJson, FromJson, Inhabited

structure Pull where
  since : Int
  pending : Array String
  fresh : Array String
  watch : Array String
  deriving ToJson, FromJson, Inhabited

def below (n : UInt64) : StateM UInt64 UInt64 :=
  modifyGet fun (s : UInt64) =>
    let s := s * 6364136223846793005 + 1442695040888963407
    ((s >>> 33) % n, s)

def tables : Array String := #["foods", "entries", "weights", "days", "workouts", "sets", "programs", "targets"]
def names : Array String := #["Oats", "Chicken, grilled", "Crème brûlée", "6\" sub", "Greek yogurt 2%", "Rice"]

def hex (n : UInt64) (w : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  "".pushn '0' (w - s.length) ++ s

def pad2 (n : UInt64) : String := if n < 10 then s!"0{n}" else toString n

def uuid : StateM UInt64 String := do
  let a ← below ((1 : UInt64) <<< 32)
  let b ← below ((1 : UInt64) <<< 16)
  let c ← below ((1 : UInt64) <<< 12)
  let d ← below ((1 : UInt64) <<< 14)
  let e ← below ((1 : UInt64) <<< 48)
  return s!"{hex a 8}-{hex b 4}-4{hex c 3}-{hex (0x8000 ||| d) 4}-{hex e 12}"

def entry : StateM UInt64 Json := do
  let id ← uuid
  let name := names[(← below 6).toNat]!
  let kcal := (← below 10000).toFloat / 10.0
  let qty := 1 + (← below 4)
  let day := s!"2024-{pad2 (1 + (← below 12))}-{pad2 (1 + (← below 28))}T{pad2 (← below 24)}:{pad2 (← below 60)}:00"
  let unitG ← if (← below 3) == 0 then pure Json.null else do pure (toJson (← below 500).toNat)
  let oneOff := (← below 5) == 0
  return Json.mkObj [("id", id), ("name", name), ("kcal", toJson kcal), ("qty", toJson qty.toNat), ("eaten_at", day),
    ("one_off", oneOff), ("unit_g", unitG)]

def changes (i : Nat) : StateM UInt64 Changes := do
  let mut applied := #[]
  for _ in [0:(← below 6).toNat] do applied := applied.push (← uuid)
  let seqs := (Array.range applied.size).map fun k => ((i * 10 + k : Nat) : Int)
  let mut answers := #[]
  for _ in [0:(1 + (← below 4)).toNat] do
    let url := s!"/api/{tables[(← below 8).toNat]!}?from={← below 30}"
    if (← below 10) == 0 then
      answers := answers.push { url, status := 400, body := Json.mkObj [("error", "a watched query is a GET under /api")],
                                reads := none, hash := none }
    else
      let mut body := #[]
      for _ in [0:(← below 20).toNat] do body := body.push (← entry)
      let mut reads := #[]
      for _ in [0:(1 + (← below 3)).toNat] do reads := reads.push tables[(← below 8).toNat]!
      answers := answers.push { url, status := 200, body := Json.arr body, reads := some reads,
                                hash := some (toString (← below ((1 : UInt64) <<< 62))) }
  return { applied, seqs, cursor := i * 7, answers }

def roundtrip [Inhabited α] [ToJson α] [FromJson α] (x : α) : α :=
  match Json.parse (toJson x).compress >>= fromJson? with
  | .ok y => y
  | .error e => panic! e

def run (n : Nat) : StateM UInt64 String := do
  let mut answers := 0
  let mut entries := 0
  let mut qty := 0
  let mut kcal := 0.0
  let mut seqs : Int := 0
  let mut reads := 0
  let mut hashes : UInt64 := 0
  let mut pending : Int := 0
  for i in [0:n] do
    let mut ps := #[]
    for _ in [0:(← below 8).toNat] do ps := ps.push (← uuid)
    let fresh := #[s!"/api/days?from={← below 30}"]
    let mut watch := #[]
    for k in [0:(← below 5).toNat] do
      watch := watch.push s!"{tables[k]!},foods /api/{tables[(← below 8).toNat]!}?from={← below 30}"
    let back := roundtrip ({ since := i, pending := ps, fresh, watch } : Pull)
    pending := pending + back.pending.size + back.watch.size + back.since
    let back := roundtrip (← changes i)
    seqs := seqs + back.seqs.foldl (· + ·) 0 + back.cursor + back.applied.size
    for a in back.answers do
      answers := answers + 1
      reads := reads + (a.reads.map (·.size)).getD 0
      hashes := hashes + (a.hash.map (·.toNat!.toUInt64)).getD 0
      if let .ok es := a.body.getArr? then
        for e in es do
          entries := entries + 1
          qty := qty + (e.getObjValAs? Nat "qty").toOption.get!
          kcal := kcal + (e.getObjValAs? Float "kcal").toOption.get!
  return s!"pulls={n} pending={pending} seqs={seqs} answers={answers} reads={reads} hashes={hashes} entries={entries} qty={qty} kcal10={(kcal * 10.0).round.toInt64}"

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  IO.println ((run n).run' 5)
