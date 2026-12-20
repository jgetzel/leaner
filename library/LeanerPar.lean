namespace LeanerPar

@[specialize] def mapRange (f : Float → Float) (a : FloatArray) (lo hi : Nat) : FloatArray :=
  if lo < hi then mapRange f (a.set! lo (f (a.get! lo))) (lo + 1) hi else a
termination_by hi - lo

@[specialize] def mapRangeA [Inhabited α] (f : α → α) (a : Array α) (lo hi : Nat) : Array α :=
  if lo < hi then mapRangeA f (a.set! lo (f a[lo]!)) (lo + 1) hi else a
termination_by hi - lo

@[noinline] def getRow (a : @& FloatArray) (off w : @& Nat) : FloatArray :=
  (List.range w).foldl (fun r j => r.push (a.get! (off + j))) (FloatArray.emptyWithCapacity w)

@[noinline] def setRow (a : FloatArray) (off w : @& Nat) (row : @& FloatArray) : FloatArray :=
  (List.range (min w row.size)).foldl (fun a j => a.set! (off + j) (row.get! j)) a

@[specialize] def rowsRange (f : Nat → FloatArray → FloatArray) (a : FloatArray) (w lo hi : Nat) : FloatArray :=
  if lo < hi then rowsRange f (setRow a (lo * w) w (f lo (getRow a (lo * w) w))) w (lo + 1) hi else a
termination_by hi - lo

structure Frozen (α : Type) where
  private mk ::
  value : α
  stamp : Nat

@[extern c inline "lean_ctor_get(#2, 0)"] opaque Frozen.val (f : @& Frozen α) : α := f.value

class Frozen.Machine : Prop where
  val_eq : ∀ {α : Type} (f : Frozen α), Frozen.val f = f.value

@[inline] unsafe def freezeImpl (a : α) : BaseIO (Frozen α) := do
  Runtime.markPersistent (Frozen.mk a 0)

@[implemented_by freezeImpl] opaque freeze (a : α) : BaseIO (Frozen α) := pure (Frozen.mk a 0)

@[specialize, noinline] def join (f : α → γ) (g : β → δ) (a : α) (b : β) : γ × δ := (f a, g b)

end LeanerPar

@[inline] def FloatArray.parMap (a : FloatArray) (f : Float → Float) : FloatArray := LeanerPar.mapRange f a 0 a.size

@[inline] def Array.parMap [Inhabited α] (a : Array α) (f : α → α) : Array α := LeanerPar.mapRangeA f a 0 a.size

@[inline] def FloatArray.parRows (a : FloatArray) (w : Nat) (f : Nat → FloatArray → FloatArray) : FloatArray :=
  LeanerPar.rowsRange f a w 0 (a.size / w)
