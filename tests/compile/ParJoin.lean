import LeanerPar

def mapF (a : FloatArray) (k : Float) : FloatArray := Id.run do
  let mut a := a
  for i in [0:a.size] do a := a.set! i (a[i]! * k + 1.0)
  return a

@[noinline] def joinMaps (a b : FloatArray) (k : Float) : FloatArray × FloatArray := LeanerPar.join (mapF · k) (mapF · (k + 1.0)) a b

@[noinline] def joinTup (a b : FloatArray) (r : UInt32) : FloatArray × (FloatArray × UInt32) :=
  LeanerPar.join (mapF · 0.5) (fun (bs, r) => (mapF bs (r % 7).toFloat, r * 1664525 + 1013904223)) a (b, r)

@[noinline] def joinPanic (a b c : FloatArray) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => (mapF x 2.0).push c[c.size + 3]!) (fun y => (mapF y 3.0).push (c[c.size + 3]! + 1.0)) a b


@[noinline] def heavy (x : Float) : Float := x * x + 1.0

def joinRec : Nat → FloatArray → FloatArray × FloatArray → FloatArray × FloatArray
  | 0, _, p => p
  | n+1, c, (a, b) => joinRec n c (LeanerPar.join (fun x => mapF x c[0]!) (fun y => mapF y c[1]!) a b)

@[noinline] def joinHoist (a b : FloatArray) (k : Float) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => x.push (heavy k)) (fun y => y.push (heavy k + 1.0)) a b

@[noinline] def joinMerge (a b : FloatArray) (k : Float) : FloatArray × FloatArray :=
  LeanerPar.join (fun x => x.push (if k > 3.0 then heavy k else 0.0)) (fun y => y.push (if k > 3.0 then heavy k else 0.0)) a b

def main : IO Unit := do
  let (x, y) := joinMaps (FloatArray.mk #[1.0, 2.0]) (FloatArray.mk #[3.0]) 1.5
  IO.println s!"{x} {y}"
