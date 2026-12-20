import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

inductive T where
  | a (x : Int) (s : String)
  | b (x : Int)

@[noinline, expect decl,
  noc "hpl_i_(un)?box\\(" "hpl_release\\("]
def mk (a : Int) : T := if a < 0 then .a (a - 1) (toString a) else .b (a + 1)
@[noinline, expect decl]
def use (a : Int) : Int := match mk a with | .a e _ => (if e < -5 then e * 2 - e else e + 1) | .b v => (if v > 7 then v + v else v - 1)
@[noinline, expect decl]
def exI (a : Int) : Except Int Int := if a < 0 then .error (a - 1) else .ok (a + 1)
@[noinline, expect decl]
def useE (a : Int) : Int := match exI a with | .error e => (if e < -5 then e * 2 - e else e + 1) | .ok v => (if v > 7 then v + v else v - 1)
@[noinline, expect decl]
def pick (b : Bool) (x y : α) : α := if b then x else y
@[noinline, expect decl]
def useP (a : Int) : Int := let e := pick (a < 3) (a - 1) (a + 1); if e < -5 then e * 2 - e else e + 1

def edges : List Int := [0, 1, -1, 4611686018427387904, -4611686018427387905, 9223372036854775807, -9223372036854775808, 18446744073709551616, -18446744073709551616]

@[noinline, expect decl]
def round (k : Int) : Int := edges.foldl (fun acc a => acc + use (a + k) + useE (a - k) + useP (a * (k + 1))) 0

@[expect flags "--runtime" "lean", run]
def main (args : List String) : IO Unit := do
  let d : Int := args.length
  IO.println s!"{round d}"
  let a ← liveBlocks
  let r := round (1 + d) - round (2 + d) == 0
  let b ← liveBlocks
  IO.println s!"{r} leak {(b : Int) - a}"
