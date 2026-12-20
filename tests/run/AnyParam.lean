import Leaner.Annot.Expect
@[noinline] def hAdd3 (a b c : UInt64) : UInt64 := a * 3 + b + c
@[noinline] def hApp (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)

def hIdN {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdN n f
def hIdA {α : Type} : Nat → Array α → Array α
  | 0, f => f
  | n + 1, f => hIdA n f.reverse
def hIdL {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hIdL n f
def hIdLA {α : Type} : Nat → Array α → Array α
  | 0, f => f
  | n + 1, f => hIdLA n f.reverse

@[noinline, expect decl] def anyPair (a : UInt64) : Nat :=
  let pr := hIdN 1 ((if a % 2 == 0 then none else some #[a] : Option (Array UInt64)), (421 : Nat))
  (match pr.1 with | some p => p.size | none => 2) + pr.2
@[noinline, expect decl] def anyFn (a : UInt64) : UInt64 :=
  (hIdN 1 hApp) (hAdd3 a 2) 4235361 + hIdN 2 (hAdd3 42420) 4 a
@[noinline, expect decl] def anyArrP (a : UInt64) : UInt64 :=
  (hIdA 1 #[(a, a + 1), (a, 7)]).foldl (fun s p => s + p.1 * p.2) 0
@[noinline, expect decl] def anyArrF (a : UInt64) : UInt64 :=
  (hIdA 2 #[hApp (hAdd3 a 2), hAdd3 a 4]).foldl (fun s f => f s) 5
@[noinline, expect decl] def anyPairL (a : UInt64) : Nat :=
  let pr := hIdL 1 ((if a % 2 == 0 then none else some #[a] : Option (Array UInt64)), (421 : Nat))
  (match pr.1 with | some p => p.size | none => 2) + pr.2 +
  ((hIdLA 1 #[(a, a + 1), (a, 7)]).foldl (fun (s : UInt64) (p : UInt64 × UInt64) => s + p.1 * p.2) 0).toNat
@[noinline] def leanFn (a : UInt64) : UInt64 :=
  (hIdL 1 hApp) (hAdd3 a 2) 4235361 + (hIdLA 2 #[hApp (hAdd3 a 2), hAdd3 a 4]).foldl (fun s f => f s) 5

@[expect run] def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  IO.println s!"{anyPair z} {anyPair (z + 1)} {anyFn z} {anyArrP (z + 3)} {anyArrF z} {anyPairL z} {anyPairL (z + 1)} {leanFn z}"
