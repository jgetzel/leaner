import Leaner.Annot.Expect
import Std.Data.HashMap
open Std

@[noinline, expect decl] def lookS (m : HashMap String String) (k : String) : Nat :=
  match m.get? k with
  | some v => v.length
  | none => 1000

@[noinline, expect decl] def lookL (m : HashMap String (List Nat)) (k : String) : Nat :=
  match m.get? k with
  | some v => v.foldl (· + ·) 0
  | none => 2000

@[noinline, expect decl] def orElse {α : Type} (a b : Option α) : Option α :=
  match a with
  | some _ => a
  | none => b

@[noinline, expect decl] def half (x : UInt64) : Option UInt64 := if x % 3 == 0 then none else some (x / 2 + 0xffffffff00000000)

@[noinline, expect decl] def viaAny (n : Nat) : UInt64 := Id.run do
  let mut a : UInt64 := 0
  for i in [0:n] do
    match orElse (half i.toUInt64) (half (i.toUInt64 + 1)) with
    | some v => a := a + v
    | none => a := a + 1
  return a

@[expect run,
  c "^static hpl_v[0-9]* hpl_l_Std_DHashMap_Internal_AssocList_get_x3f_.*\\{$"]
def main : IO Unit := do
  let ms : HashMap String String := (List.range 50).foldl (fun m i => m.insert s!"k{i}" (toString (i * 7919))) {}
  let ml : HashMap String (List Nat) := (List.range 50).foldl (fun m i => m.insert s!"k{i}" (List.range i)) {}
  let mut t := 0
  for i in [0:60] do
    t := t + lookS ms s!"k{i}" + lookL ml s!"k{i}"
  IO.println s!"{t} {viaAny 100}"
