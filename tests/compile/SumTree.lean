import Leaner.Annot.Expect
inductive E where
  | a (s : String)
  | b (s t : String)
  | c (s : String) (n : Nat)

inductive C where
  | «let» (x : Nat) (e : E) (k : C)
  | ret (x : Nat)

@[noinline] def simp (x : Nat) (e : E) : Option (Nat × E) :=
  match e with
  | .c s n => if n % 3 == 0 then some (x + 1, .a s) else some (x, e)
  | .b s _ => if s.length > 4 then none else some (x, e)
  | _ => some (x, e)

structure St where
  seen : Nat
  names : List String
  last : String

abbrev M := ReaderT Nat (StateT St (Except String))

@[noinline] def simpM (x : Nat) (e : E) : M (Option (Nat × E)) := do
  modify fun s => { s with seen := s.seen + 1 }
  if x == 1000000000 then throw "too far"
  return simp x e

partial def rw : C → M C
  | .let x e k => do
    let r ← simpM x e
    let k' ← rw k
    return match r with
      | some (x', e') => .let x' e' k'
      | none => k'
  | .ret x => return .ret x

def collect : C → List (Nat × E) → List (Nat × E)
  | .let x e k, acc => collect k ((x, e) :: acc)
  | .ret _, acc => acc

def rebuild : List (Nat × E) → C → C
  | [], k => k
  | (x, e) :: rest, k => rebuild rest (.let x e k)

def weight : E → Nat
  | .a s => s.length | .b s t => s.length + 2 * t.length | .c s n => s.length + n

def sum : C → Nat
  | .let x e k => x + weight e + sum k
  | .ret x => x

@[expect run, herr "^sum\t.*\tkept\tE\tfield of recursive C$" under "--explain", herr "^sum\t.*\tby-value\tE\t" under "--explain" × 0, herr "^sum\t.*\tby-value\tE\t" under "--explain -Z disable=recfield", variant "-Z disable=recfield"]
def main (args : List String) : IO Unit := do
  let mut c := C.ret 0
  for i in [0:10000 + args.length] do
    c := .let i (match i % 3 with | 0 => E.a (toString i) | 1 => .b (toString i) "x" | _ => .c "y" i) c
  let some r := ((rw c >>= rw).run 0 |>.run { seen := 0, names := [], last := "" }).toOption | throw (IO.userError "rw")
  let r := r.1
  let r := rebuild (collect r []) (.ret 1)
  IO.println s!"{sum r}"
