import Leaner.Annot.Expect
@[expect run,
  c "^/\\* hpl: main \\*/$",
  noc "hpl_a[0-9]*_(un)?box" in "^main$"]
def main : IO Unit := do
  let extra := (← IO.getEnv "HPL_MAIN_BODY").map (·.length) |>.getD 0
  let n := 1000 + extra
  let mut a : Array Float := #[]
  for i in [0:n] do a := a.push (i.toFloat * 0.5)
  let mut b : Array UInt64 := #[]
  for i in [0:n] do b := b.push (i.toUInt64 * 3 + 1)
  let mut s : Float := 0
  for i in [0:n] do s := s + a[i]! * (b[i]!.toFloat)
  let mut t : UInt64 := 0
  for x in b do t := t + x
  IO.println s!"mainbody {s} {t}"
