import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

inductive Res where
  | ok (rest : List Nat) (v : Nat)
  | err (rest : List Nat) (msg : String)

abbrev P := List Nat → Res

@[noinline, expect decl] def tok (p : Nat → Bool) : P
  | [] => .err [] "eof"
  | x :: xs => if p x then .ok xs x else .err (x :: xs) "unexpected"

@[noinline, expect decl,
  c "lean_dec_ref_known\\(x_[0-9]*, 2\\)" in "^firstOf.*$" under "-Z disable=callpat"]
def firstOf : List P → P
  | [], s => .err s "none"
  | p :: ps, s => match p s with
    | .ok s v => .ok s v
    | .err s _ => firstOf ps s

@[noinline, expect decl,
  c "^static const lean_closure_object l_step___k[0-9_]+ = " in "^step$" under "-Z disable=callpat",
  noc "lean_alloc_closure|(lean|hpl)_alloc_ctor" in "^step$" under "-Z disable=callpat"]
def step (s : List Nat) : Res := firstOf [tok (· % 3 == 0), tok (· % 2 == 0), tok (· > 1000 ^ 7)] s
@[noinline, expect decl,
  noc "(lean|hpl)_alloc_ctor" in "^dflt$" under "-Z disable=callpat"]
def dflt (o : Option (Nat × Nat)) : Nat × Nat := o.getD (3, 4)

@[noinline, expect decl] partial def many (acc : Array Nat) (s : List Nat) : Array Nat × Nat :=
  match step s with
  | .ok s v => many (acc.push v) s
  | .err s m => (acc, s.length + m.length)

@[noinline, expect decl] def mkPair (i : Nat) : String × List Nat := (toString i, [i])
@[noinline, expect decl,
  c "hpl_dec_known\\(x_[0-9]*, 0\\)" under "-Z disable=callpat"]
def lens (i : Nat) : Nat := ([mkPair i, mkPair (i + 2)].map fun p => p.1.length + p.2.length).foldl (· + ·) (toString (i + 1)).length

@[noinline, expect decl,
  c "^static const lean_string_object l_brack___k[0-9_]+ = " in "^brack$" under "-Z disable=callpat",
  c "(lean|hpl)_alloc_ctor" in "^brack$" under "-Z disable=callpat" × 2]
def brack (f : Std.Format) : Std.Format := Std.Format.text "[" ++ f ++ Std.Format.text "]"

@[noinline, expect decl,
  variant "-Z disable=callpat"]
def run (n big : Nat) : Nat := Id.run do
  let mut h := 0
  for i in [0:n] do
    let xs := (List.range 40).map fun j => if (i + j) % 11 == 10 then 7 + big else (i * 7 + j * 6 + big * (j % 2)) % (97 + big)
    let (a, k) := many #[] xs
    let (p, q) := dflt (if i % 2 == 0 then none else some (i, k))
    h := (h * 31 + a.foldl (· + ·) 0 + a.size * 1000 + k + p * 3 + q + lens (i + big) + (brack (Std.Format.text (toString i))).pretty.length) % (1000000007 + big)
  return h

@[expect flags "--runtime" "lean", run, out last "^leak [0-9-]* 0$"] def main (args : List String) : IO Unit := do
  let d := args.length
  IO.println s!"{run (50 + d) d} {run (50 + d) (10 ^ 30 + d)}"
  let a ← liveBlocks
  IO.println s!"{run (200 + d) d} {run (200 + d) (10 ^ 30 + (d + 1))}"
  let b ← liveBlocks
  IO.println s!"{run (201 + d) d} {run (201 + d) (10 ^ 30 + (d + 2))}"
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
