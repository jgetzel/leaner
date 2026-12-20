import Leaner.Annot.Expect

inductive Bundle : Bool → Type 1 where
  | row (keys : Array UInt64) (marks : Array UInt32) : Bundle true
  | other {α : Type} (xs : Array α) : Bundle false

@[noinline] def replace (b : Bundle true) (x : UInt64) : Bundle true :=
  match b with
  | .row ks ms => .row (ks.push x) (ms.set! 0 x.toUInt32)

@[noinline] def chain (b : Bundle true) (x : UInt64) (flip : Bool) : Bundle true :=
  match b with
  | .row ks ms =>
    let ks := if flip then ks.push x else ks.pop
    .row (ks.push (x + 1)) ms

@[noinline] def shareKeys (b : Bundle true) (x : UInt64) : Bundle true × Array UInt64 :=
  match b with
  | .row ks ms =>
    let keys := ks.push x
    (.row keys (ms.push x.toUInt32), keys)

@[noinline] def inspect (b : Bundle true) : Array UInt64 × Array UInt32 :=
  match b with
  | .row ks ms => (ks, ms)

@[expect run,
  noc "hpl_a[0-9]+_(unbox|box)" in "^replace$",
  noc "hpl_a[0-9]+_(unbox|box)" in "^chain$",
  c "lean_array_push" in "^replace$",
  c "lean_array_push" in "^chain$",
  c "lean_array_push" in "^shareKeys\\._hpl$",
  c "hpl_a[0-9]+_push" in "^shareKeys\\._hpl$"]
def main (args : List String) : IO Unit := do
  let x := (args.headD "9").toNat!.toUInt64
  let b : Bundle true := .row #[x, x+1] #[1,2,3]
  let u := replace b (x+2)
  IO.println (inspect (chain u x false), inspect (chain u x true), inspect u, inspect b)
  let (v, keys) := shareKeys b (x+7)
  IO.println (inspect v, keys, inspect b)
