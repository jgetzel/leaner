structure Ent where
  x : Float32
  y : Float32
  vx : Float32
  kind : UInt32
  deriving Inhabited

def libBehaviours (c : Float32) : Array (Ent → Ent) := #[
  fun e => { e with x := e.x + c },
  fun e => { e with y := e.y * c },
  fun e => { e with vx := -e.vx, x := e.x - 1.0 }]

def libScale (k : UInt64) : UInt64 → UInt64 := fun x => x * k + 1

@[noinline] def applyAll (fs : List (UInt64 → UInt64)) (x : UInt64) : UInt64 := fs.foldl (fun a f => f a) x

structure Fn where
  fn : UInt64 → UInt64

@[noinline] def partialApply (f : UInt64 → UInt64 → UInt64) (a : UInt64) : Fn := ⟨f a⟩

@[noinline] def spawnApply (f : Ent → Ent) (e : Ent) : Ent := (Task.spawn fun _ => f e).get
