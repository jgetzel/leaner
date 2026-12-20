import Leaner.Annot.Expect

structure Box (β : Unit → Type) where
  present : Bool
  value : β ()

@[noinline] def pick (w : Box (fun _ => α)) (fallback : α) : α :=
  if w.present then w.value else fallback

@[noinline] def lookupBoth (a : Box (fun _ => Array Nat)) (b : Box (fun _ => Array String)) :=
  ((pick a #[]).toList, (pick b #[]).toList)

structure Rows where
  ids : List Nat
  groups : List (List Nat)

@[noinline] def updateBoth (s : Rows) (i : Nat) :=
  (s.ids.set i 0, s.groups.set i [])

@[noinline] def takeBoth (x : String) (y i : Nat) :=
  ([x, x].take i, [y, y].take i)

@[expect run, flags "--strict"]
def main : IO Unit := do
  for b in [true, false] do
    IO.println (lookupBoth ⟨b, #[6, 4]⟩ ⟨!b, #["one", "two"]⟩)
  for i in [0, 1, 3] do
    IO.println (updateBoth ⟨[1, 2], [[3], [4]]⟩ i)
    IO.println (takeBoth "ok" 7 i)
