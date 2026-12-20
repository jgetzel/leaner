import Leaner.Annot.Expect
inductive Slot where
  | erased | obj (i : Nat) | us (i : Nat) | sc (a b : Nat)

inductive Loc where
  | obj (i : Nat) | us (i : Nat) | sc (a : Nat)

def Loc.n : Loc → Nat
  | .obj i => i | .us i => i + 1 | .sc a => a + 2

abbrev M := EStateM String Nat

@[noinline] def tyOf (deep : Bool) (s : String) : M (Option String) := do
  modify (· + 1)
  if s.length > 6 then throw "long"
  return if deep && s.length % 3 == 0 then none else some (s ++ "!")

mutual
@[expect emitted] partial def go (s : String) (depth : Nat) : M (Option String) := do
  if depth > 3 then return none
  if s.length == 2 then
    match ← structOf false #[.obj depth, .erased] #[s ++ "a", s] (depth + 1) with
    | some l => return some (toString l.length)
    | none => return none
  tyOf false s

@[expect emitted] partial def structOf (deep : Bool) (layout : Array Slot) (tys : Array String) (depth : Nat) : M (Option (List (Loc × String))) := do
  unless tys.size == layout.size do return none
  let mut fs := #[]
  for (fi, ft) in layout.zip tys do
    let loc ← match fi with
      | .erased => continue
      | .obj i => pure (Loc.obj i)
      | .us i => pure (Loc.us i)
      | .sc a b => pure (Loc.sc (a + b))
    let pt ← if deep then tyOf true ft else pure none
    let fty ← match pt with
      | some t => pure t
      | none => match ← go ft (depth + 1) with
        | some t => pure t
        | none => return none
    match fty.length, loc with
    | 0, _ => return none
    | _, _ => pure ()
    fs := fs.push (loc, fty)
  if fs.isEmpty then return none
  return some fs.toList
end

@[expect run,
  noc "hpl_nc_lean_(float_|byte_|)array_push\\(x" in "\\._hpl_fast$",
  variant "-T certify"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 40
  let layout := (Array.range n).map fun i =>
    if i % 4 == 0 then Slot.erased else if i % 4 == 1 then .obj i else if i % 4 == 2 then .us i else .sc i 1
  let tys := (Array.range n).map toString
  let viaRef ← IO.mkRef structOf
  for deep in [false, true, false, true] do
    let f ← if deep then viaRef.get else pure structOf
    viaRef.modify fun g => g
    match (f (n % 2 == 0 && deep) layout tys 0).run 0 with
    | .ok (some r) k => IO.println s!"{r.length} {r.foldl (fun s (l, t) => s + l.n + t.length) 0} {k}"
    | .ok none k => IO.println s!"none {k}"
    | .error e k => IO.println s!"error {e} {k}"
