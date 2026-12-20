import tests.run.TupHintRetLib

import Leaner.Annot.Expect

abbrev Fn := Nat → Except String Nat

inductive Ex where
  | lit (n : Nat)
  | add (a b : Ex)
  | neg (a : Ex)

def Ex.compile : Ex → Fn
  | .lit n => fun _ => .ok n
  | .add a b => let fa := a.compile; let fb := b.compile; fun env => do return (← fa env) + (← fb env)
  | .neg a => let fa := a.compile; fun env => do return (← fa env) + 1

def Access.run (env : Nat) : Access Fn → Nat
  | .ordered _ a => a.run env
  | .full => 0
  | .rowidEq e => (e env).toOption.getD 0
  | .rowidIn items => items.foldl (fun s e => s + ((e env).toOption.getD 0)) 0
  | .rowidRange lo hi => (lo.map fun (e, _) => (e env).toOption.getD 0).getD 0 + (hi.map fun (e, _) => (e env).toOption.getD 0).getD 0
  | .index _ _ eqs lo hi => eqs.foldl (fun s (e, _) => s + ((e env).toOption.getD 0)) 0 + (lo.map fun (e, _) => (e env).toOption.getD 0).getD 0 + (hi.map fun (e, _, _) => (e env).toOption.getD 0).getD 0
  | .auto keys => keys.foldl (fun s (_, e, _, _) => s + ((e env).toOption.getD 0)) 0

@[noinline] def hoistA (a : Access Ex) (k : Nat) : Access Ex := match a with
  | .rowidEq e => .rowidEq (.add e (.lit k))
  | .rowidIn items => .rowidIn (items.map fun e => .neg e)
  | a => a.map (fun e => .add e (.lit k))

@[noinline] def build (a : Access Ex) : Access Fn := a.map Ex.compile

@[expect run, record "retry" × 0] def main : IO Unit := do
  let n := (← IO.getEnv "HPL_TUP_HINT_RET").map (·.length) |>.getD 0
  let a : Access Ex := .ordered true (.rowidRange (some (.lit n, true)) (some (.neg (.lit 3), false)))
  IO.println ((build (hoistA a n)).run n)
