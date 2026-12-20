import Leaner.Annot.Expect
inductive E where
  | a (s : String)
  | b (s t : String)
  | c (s : String) (l : List String)
  | d (x : Array String) (s : String)
  | e (s : String) (k : UInt8)

structure Out where
  seen : List E
  n : Nat

@[noinline] def step (e : E) (o : Out) : Out :=
  let n := match e with
    | .a s => s.length
    | .b s t => s.length + t.length * 2
    | .c s l => s.length + l.length * 3
    | .d x s => x.size + s.length * 5
    | .e s k => s.length + k.toNat
  let e := match e with
    | .e s k => if k == 7 then E.a s else e
    | _ => e
  if n > 1000000 then o else { seen := e :: o.seen, n := o.n + n }

def copy : List E → Out → Out
  | [], o => o
  | e :: es, o => copy es (step e o)

def len : E → Nat
  | .a s | .b s _ | .c s _ | .d _ s | .e s _ => s.length

@[expect allocs hpl "" ≤ 37000]
def main (args : List String) : IO Unit := do
  let mut es : List E := []
  for i in [0:10000 + args.length] do
    es := (match i % 5 with
      | 0 => E.a (toString i) | 1 => .b (toString i) "x" | 2 => .c "y" [toString i] | 3 => .d #[toString i] "z" | _ => .e "w" (i % 9).toUInt8) :: es
  let o := copy es { seen := [], n := 0 }
  IO.println s!"{o.seen.length} {o.n} {o.seen.foldl (fun a e => a + len e) 0}"
