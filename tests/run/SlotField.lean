import Leaner.Annot.Expect
structure Key3 where
  a : Array Nat
  b : String
  c : Nat

inductive Path3 (E : Type) where
  | full
  | eq (e : E)
  | idx (root : UInt32) (ki : Key3) (eqs : Array (E × Nat)) (lo hi : Option (E × Bool))

inductive Src where
  | table (root : UInt32) (n : Nat) (ipk : Option Nat) (rc : Array Bool) (d : Array String) (base : Nat) (acc : Path3 String) (l r : Bool) (lay : Array Nat) (on : Array String)
  | sub (n : Nat) (base : Nat) (l r : Bool) (on : Array String)
  | cte (id n base : Nat) (l : Bool)
  | tvf (fn : String) (args : Array String) (n : Nat)

@[noinline] def plan (k : Nat) : Src :=
  let acc : Path3 String := if k % 3 == 0 then .full else if k % 3 == 1 then .eq s!"e{k}" else
    .idx (UInt32.ofNat k) { a := #[k, k + 1], b := s!"ki{k}", c := k * 2 } #[(s!"q{k}", k)] (some (s!"lo{k}", true)) none
  .table (UInt32.ofNat k) k (some k) #[true, false] #["d"] (k + 1) acc false (k % 2 == 0) #[k] #["on"]

@[noinline] def width : Path3 String → Nat
  | .full => 0
  | .eq e => e.length
  | .idx r ki eqs lo hi => r.toNat + ki.a.size + ki.b.length + ki.c + eqs.size + (lo.map (·.1.length)).getD 0 + (hi.map (·.1.length)).getD 0

@[noinline] def use (srcs : Array Src) : Array (Array Bool × Nat) :=
  srcs.mapIdx fun i s => match s with
    | .table _ n _ rc _ _ acc _ _ _ _ => (rc.push (i % 2 == 0), n + width acc)
    | .sub n _ _ _ _ => (#[], n)
    | .cte _ n _ _ => (#[true], n)
    | .tvf _ args n => (args.map (·.isEmpty), n)

@[expect run]
def main : IO Unit := do
  let srcs := (List.range 7).toArray.map plan
  let srcs := (srcs.push (Src.sub 3 4 true false #[])).push (Src.tvf "f" #["", "x"] 2)
  for (a, n) in use srcs do
    IO.println s!"{a} {n}"
