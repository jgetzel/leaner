import tests.compile.HookArgLib
import Leaner.Annot.Expect

@[noinline] def mkOther (k : Nat) : Other := ⟨k, fun s => match s with
  | { a0, a5, .. } => a0.length + k > a5.length⟩

@[export hookarg_mode] def mode (c : Cx) (xt : Nat × List Nat) : Option (Nat × Bool) :=
  let x := xt.1
  if c.inferable x && !c.exported x then some (x, xt.2.contains x)
  else if c.adts.contains x then some (x + 1, (c.extra x).isEmpty)
  else none

@[extern "hookarg_mode"] opaque modeE (c : Cx) (xt : Nat × List Nat) : Option (Nat × Bool)

@[noinline] def applyAll (g : α → β) (xs : List α) : List β := xs.map g

@[expect run, flags "--hpli" "{dir}/hpli"]
def main (args : List String) : IO UInt32 := do
  let k := args.length
  let o := mkOther k
  let c : Cx := { adts := [0, 1, 2], inferable := (· % 2 == 1 + k), exported := (· > 7) }
  let g : Nat × List Nat → Option (Nat × Bool) := mode c
  let rs := (List.range 6).map fun i => g (i, [i, k])
  let rs2 := applyAll (modeE c) ((List.range 6).map fun i => (i + k, [i]))
  IO.println s!"{o.f {} } {o.tag} {rs} {rs2}"
  return 0
