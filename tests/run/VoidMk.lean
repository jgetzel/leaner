import Leaner.Annot.Expect
@[expect decl] def mkRef {α β : Type} [Inhabited β] (arr : Array α) : ST.Ref β (Array α) :=
  let st : ST β (ST.Ref β (Array α)) := ST.Prim.mkRef arr
  st (ST.Internal.Void.mk default) |>.val

@[expect decl] def getRefValue {α β : Type} [Inhabited β] (ref : ST.Ref β (Array α)) : Array α :=
  let st := ST.Prim.Ref.get ref
  st (ST.Internal.Void.mk default) |>.val

@[noinline, expect decl] def voidSum (n : Nat) : Nat :=
  let r : ST.Ref Nat (Array Nat) := mkRef (Array.range n)
  (getRefValue r).foldl (· + ·) 0

@[expect run] def main (args : List String) : IO Unit := do
  IO.println s!"{voidSum args.length} {voidSum (args.length + 10)}"
