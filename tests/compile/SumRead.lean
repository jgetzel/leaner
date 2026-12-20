import Leaner.Annot.Expect
inductive Op where
  | push (n : Int)
  | load (k : Nat)
  | name (s : String)
  | add | halt
deriving Inhabited

@[noinline, expect decl,
  c "^(x_[0-9]+) = lean_array_(f|u)?get_borrowed\\(" "…" "switch \\(lean_(obj_tag|is_scalar)\\(\\1\\)\\)" in "(^|\\.)run(\\.|$)",
  noc "hpl_v[0-9]+_unboxm?(_s)?\\(" in "(^|\\.)(run|overwrite)(\\.|$)"]
def run (code : Array Op) (fuel : Nat) : Int := Id.run do
  let mut acc : Int := 0
  let mut pc := 0
  let mut fuel := fuel
  while fuel > 0 do
    fuel := fuel - 1
    let ins := code[pc]!
    match ins with
    | .push n => acc := acc + n; pc := pc + 1
    | .load k => acc := acc * 3 + k; pc := pc + 1
    | .name s => acc := acc + s.length; pc := pc + 1
    | .add | .halt =>
      match ins with
      | .add => acc := acc % 1000003; pc := 0
      | _ => break
  return acc

@[noinline, expect decl] def overwrite (code : Array Op) (i : Nat) : Array Op × Nat :=
  let e := code[i]!
  let code := code.set! i .halt
  match e with
  | .name s => (code, s.length)
  | .push n => (code, n.toNat)
  | _ => (code, 0)

@[expect run] def main (args : List String) : IO Unit := do
  let k := args.length
  let code := #[Op.push (5 + k), .load 7, .name (toString (k + 123456)), .push (-2), .add]
  let (c2, n) := overwrite (code.push (.name (toString (k + 99)))) 5
  IO.println s!"{run code 1000} {run (code.set! 4 .halt) 1000} {n} {c2.size} {(overwrite c2 0).2}"
