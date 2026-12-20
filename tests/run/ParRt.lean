import HplRt.Par
open HplRt.Raw HplRt.Par

def logAt : USize := 2048

def note (j : USize) : BaseIO UInt8 := do
  let n ← load logAt
  let _ ← store (logAt + 8 + 8 * n) (← load (j + 32))
  store logAt (n + 1)

def square (j : USize) : BaseIO UInt8 := do
  let _ ← note j
  let n ← load (j + 40)
  store (j + 48) (n * n + 1)

def job (i : USize) : USize := 4096 + 64 * i

def mk (j code id input : USize) : BaseIO UInt8 := do
  let _ ← store j code
  let _ ← store (j + 32) id
  store (j + 40) input

def parent (j : USize) : BaseIO UInt8 := do
  let _ ← note j
  let k ← load (j + 40)
  let sq ← codeOf square
  let a := job (32 + 2 * k)
  let b := job (33 + 2 * k)
  let _ ← mk a sq (100 + 2 * k) (k + 10)
  let _ ← mk b sq (101 + 2 * k) (k + 20)
  let _ ← fork a
  let _ ← fork b
  let _ ← join b
  let _ ← join a
  store (j + 48) ((← load (a + 48)) + (← load (b + 48)))

def results (ids : List USize) : BaseIO String := do
  let mut s := ""
  for i in ids do
    s := s ++ s!" {← load (job i + 48)}"
  return s

def main : IO Unit := do
  let sq ← codeOf square
  let pa ← codeOf parent
  for i in [0:8] do
    let _ ← mk (job i.toUSize) sq i.toUSize (i.toUSize * 3)
  for i in [1:8] do
    let _ ← fork (job i.toUSize)
  let _ ← call sq (job 0)
  for i in [1:8] do
    let _ ← join (job (8 - i).toUSize)
  IO.println s!"loop:{← results ((List.range 8).map (·.toUSize))}"
  let _ ← mk (job 10) pa 10 0
  let _ ← mk (job 11) pa 11 1
  let _ ← fork (job 10)
  let _ ← fork (job 11)
  let _ ← join (job 11)
  let _ ← join (job 10)
  IO.println s!"nested:{← results [10, 11]}"
  let _ ← mk (job 20) sq 20 5
  let _ ← detach (job 20) false
  let _ ← join (job 20)
  let _ ← mk (job 21) sq 21 6
  let _ ← detach (job 21) false
  let d ← drop (job 21)
  IO.println s!"detach:{← results [20]} dropped={if d == queued then "queued" else if d == done then "done" else "running"}"
  let n ← load logAt
  let mut order := ""
  for i in [0:n.toNat] do
    order := order ++ s!" {← load (logAt + 8 + 8 * i.toUSize)}"
  IO.println s!"order:{order}"
  IO.println s!"queue empty={(← load ((← pool) + 8)) == 0 && (← load ((← pool) + 16)) == 0}"
