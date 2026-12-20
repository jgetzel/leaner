import Leaner.Annot.Expect
structure Ent where
  x : Float32
  v : Float32
  kind : UInt32
  deriving Inhabited

structure World where
  ents : Array Ent
  heat : Array Float32
  sum : Float32 := 0
  tick : UInt64 := 0

def move (w : World) : World := { w with ents := w.ents.map fun e => { e with x := e.x + e.v } }

def cool (w : World) : World := { w with heat := Array.zipWith (fun h e => h * 0.5 + e.x) w.heat w.ents }

def total (w : World) : World := { w with sum := w.heat.foldl (· + ·) 0 }

def behaviours (c : Float32) : Array (Ent → Ent) := #[
  fun e => { e with x := e.x * c },
  fun e => { e with v := -e.v },
  fun e => { e with x := e.x + c, v := e.v * 0.5 },
  fun e => e]

def behave (bs : Array (Ent → Ent)) (w : World) : World :=
  let ents := w.ents.map fun e => bs[e.kind.toNat]! e
  { w with ents, tick := ents.foldl (fun s e => s + e.x.toBits.toUInt64) w.tick }

def byName (bs : Array (Ent → Ent)) : String → Option (World → World)
  | "move" => some move | "cool" => some cool | "total" => some total | "behave" => some (behave bs)
  | _ => none

@[expect emitted] def frameOf (systems : List (World → World)) (w : World) : World := systems.foldl (fun w sys => sys w) w

@[expect emitted] def frame (w : World) : World := total (cool (move w))

@[expect run,
  allocs hpl "1000 30 1" - hpl "1000 03 1" within 0,
  allocs hpl "1000 30 0" - hpl "1000 03 0" within 0,
  allocs hpl "777 30 1 7 move,behave,behave,total" - hpl "777 03 1 7 move,behave,behave,total" within 0,
  c "lean_closure_fun\\(x_[0-9]+\\) == \\(void\\*\\)" in "^List\\.foldl\\._at_\\.frameOf\\.spec_0\\._hpl$",
  c "^(x_[0-9]+) = hpl_s[0-9]+_boxm?_s\\(" "^x_[0-9]+ = lean_apply_1\\(x_[0-9]+, \\1\\);$"
    in "^List\\.foldl\\._at_\\.frameOf\\.spec_0\\._hpl$"]
def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 100
  let steps := (args[1]? >>= String.toNat?).getD 10
  let mode := (args[2]? >>= String.toNat?).getD 1
  let c := ((args[3]? >>= String.toNat?).getD 3).toFloat32
  let some systems := ((args[4]?.getD "move,cool,total,behave").splitOn ",").mapM (byName (behaviours c)) | return 2
  let mut w : World := { ents := (Array.range n).map fun i => { x := i.toFloat.toFloat32, v := 1, kind := (i % 4).toUInt32 },
                         heat := Array.replicate n 0 }
  for _ in [0:steps] do
    w := if mode == 1 then frameOf systems w else frame w
  IO.println s!"{w.sum.toBits} {w.tick} {w.ents.size}"
  return 0
