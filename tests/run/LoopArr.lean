import Leaner.Annot.Expect
structure Ag where
  name : String
  n : Nat
  live : Bool

class Out (m : Type → Type) where
  out : String → m Unit

abbrev App := ExceptT String (ReaderT Nat IO)
instance : Out App where
  out s := do IO.println s!"{← read} {s}"

@[noinline] def mkAgs (k : Nat) : List Ag :=
  (List.range k).map fun i => { name := s!"a{i}", n := i * 7 % 13, live := i % 3 != 0 }

variable {m : Type → Type} [Monad m] [MonadExceptOf String m] [Out m]

@[nospecialize, expect emitted,
  allocs hpl "400" - hpl "200" - lean "400" + lean "200" ≤ 200]
def state (ags : List Ag) : m (Option Nat × Array (Nat × Bool × String)) := do
  let mut reads : Option Nat := none
  let mut agsA : Array (Nat × Bool × String) := #[]
  for x in ags do
    if x.live then
      reads := some (reads.getD 0 + x.n)
      Out.out s!"live {x.name} {x.n}"
    else
      if x.n > 12 then throw s!"bad {x.name}"
      if x.n > 5 then
        Out.out s!"idle {x.name}"
    let s := if x.name.length > 2 then x.name ++ "!" else x.name
    agsA := agsA.push (x.n, x.live, s)
  return (reads, agsA)

@[expect run] def main (args : List String) : IO Unit := do
  let k := (args.head? >>= String.toNat?).getD 50
  match ← (state (m := App) (mkAgs k)).run.run 7 with
  | .ok (r, a) => IO.println s!"{r} {a.size} {a.foldl (fun acc (n, _, s) => acc + n + s.length) 0}"
  | .error e => IO.println e
