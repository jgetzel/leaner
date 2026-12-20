import Leaner.Annot.Expect
def step (m : Array Int) (k : Nat) : Array Int :=
  Array.ofFn (n := m.size) fun i => m[i]! * (k : Int) - (if i.val + 1 < m.size then m[i.val + 1]! else 0)

def loop : Nat → Array Int → Array Int
  | 0, m => m
  | k+1, m => loop k (step m k)

def stepF (m : Array Float) : Array Float :=
  Array.ofFn (n := m.size) fun i => 0.5 * m[i]! + (if i.val + 1 < m.size then 0.25 * m[i.val + 1]! else 1.0)

def loopF : Nat → Array Float → Array Float
  | 0, m => m
  | k+1, m => loopF k (stepF m)

@[expect run,
  c "^/\\* Array \\(Int\\)," "^static [^*]*\\* (hpl_a[0-9]+)_box\\(" "…"
    "^/\\* hpl: loop\\._hpl_fast \\*/$" "…"
    " = (hpl_l_Array_ofFn_go___redArg___hpl__lib[A-Za-z0-9_]+___hpl__cp__[0-9]+)(___hpl__f[0-9a-f]+___hpl_in_[A-Za-z0-9_]+___hpl_u)\\(" "…"
    "^static lean_object\\* \\2\\3\\(" "…"
    "^return (\\2___hpl__fast\\3)\\(" "…"
    "^static lean_object\\* \\4\\(" "…"
    "^x_[0-9]+ = \\1_push_u\\(",
  c "^/\\* Array \\(Float\\)," "^static [^*]*\\* (hpl_a[0-9]+)_box\\(" "…"
    "^/\\* hpl: loopF\\._hpl_fast \\*/$" "…"
    " = (hpl_l_Array_ofFn_go___redArg___hpl__lib[A-Za-z0-9_]+___hpl__cp__[0-9]+)(___hpl__f[0-9a-f]+___hpl_in_[A-Za-z0-9_]+___hpl_u)\\(" "…"
    "^static lean_object\\* \\2\\3\\(" "…"
    "^return (\\2___hpl__fast\\3)\\(" "…"
    "^static lean_object\\* \\4\\(" "…"
    "^x_[0-9]+ = \\1_push_u\\(",
  c "return hpl_l_Array_ofFn_go___redArg___hpl__lib[_a-zA-Z0-9]*___hpl__cp__[0-9]+" in "^step\\._hpl$",
  c "return hpl_l_Array_ofFn_go___redArg___hpl__lib[_a-zA-Z0-9]*___hpl__cp__[0-9]+" in "^stepF\\._hpl$",
  noc "hpl_a[0-9]+_(box|unbox)|lean_apply_" in "^(loop|step)F?\\._hpl(_fast|_slow)?$",
  noc "hpl_a[0-9]+_(box|unbox)|lean_apply_" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib[^ ]*\\._hpl_cp_"]
def main (args : List String) : IO Unit := do
  let n := (args.headD "2000").toNat!
  let m : Array Int := (Array.range n).map fun (i : Nat) => ((i : Int) % 7 - 3 : Int)
  let r := loop 40 m
  let f := loopF 40 ((Array.range n).map (·.toFloat))
  IO.println s!"{r.foldl (· + ·) 0 % 1000000007} {f.foldl (· + ·) 0.0}"
