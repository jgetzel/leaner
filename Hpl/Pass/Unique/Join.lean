module

public import Hpl.Pass.Unique.Lattice
import Hpl.Pass.Unique.State

public section

namespace Hpl.Unique

open Std

def meetSt (c : Ctx) (x : Var) : St × Nat → St × Nat → St
  | (.uniq sa fa, _), (.uniq sb fb, _) => let c := cells sa fa sb fb; .uniq c.1 c.2
  | (.pend p i sa fa o, _), (.pend q j sb fb _, nb) => if p == q && i == j then
        (match meetFields (.uniq sa fa) (.uniq sb fb) with | .uniq sp fs => .pend p i sp fs o | _ => .pend p i none [] o)
      else .sh { id := .join, node := nb, what := reason!"{nm c x} is a field of different values on different jumps" }
  | (.sh o, _), (.sh _, _) => .sh o
  | (.sh o, na), _ => .sh { id := .join, node := na, what := reason!"{nm c x} is not unique on the jump at {site c na}: {o.what}", arg := o.arg }
  | _, (.sh o, nb) => .sh { id := .join, node := nb, what := reason!"{nm c x} is not unique on the jump at {site c nb}: {o.what}", arg := o.arg }
  | _, (_, nb) => .sh { id := .join, node := nb, what := reason!"{nm c x} is unique on one jump and a field on the jump at {site c nb}" }
where
  meetFields : St → St → St
    | .uniq sa a, .uniq sb b =>
      let sp := spineMeet sa sb
      .uniq sp (if c.inferWidth.isSome && nullary sp then mergeCuts a b else keyFirst (spineCut sp (a ++ b) []))
    | .sh o, _ => .sh o
    | _, .sh o => .sh o
    | _, _ => .uniq none []
  cells (sa : Option Spine) (fa : List (Nat × St)) (sb : Option Spine) (fb : List (Nat × St)) : Option Spine × List (Nat × St) :=
    if nullary sa then (sb, if c.inferWidth.isSome && nullary sb then mergeCuts fa fb else fb) else
    if nullary sb then (sa, fa) else
    let sp := spineMeet sa sb
    (sp, (fa.filterMap fun (i, a) => (fb.lookup i).map fun b => (i, meetFields a b)) ++ spineCut sp fa fb)

private def conflicts (x : Var) : List (HashMap Var St) → Bool
  | [] => false
  | m :: ms => match m[x]? with
    | none => conflicts x ms
    | some (.pend p i ..) => ms.any fun m => match m[x]? with
      | none => false
      | some (.pend q j ..) => p != q || i != j
      | some _ => true
    | some _ => ms.any fun m => m[x]?.any (· matches .pend ..)

def dropped (m0 : HashMap Var St) (ms : List (HashMap Var St)) : List Var :=
  m0.fold (init := []) fun acc x _ => if conflicts x ms then x :: acc else acc

def cutDropped (c : Ctx) : Nat → List (Nat × HashMap Var St) → Option (List (Nat × HashMap Var St))
  | 0, _ => none
  | fuel + 1, js =>
    match js with
    | [] | [_] => some js
    | (_, m0) :: _ =>
      let xs := dropped m0 (js.map (·.2))
      if xs.isEmpty then some js else
      cutDropped c fuel (js.map fun (n, m) => (n, xs.foldl (fun m x => match m.get? x with
        | some (.pend ..) => secondRef c n { id := .join, node := n, what := reason!"{nm c x} is a field of a value on the jump at {site c n} and not on another jump", arg := nm c x } x m
        | _ => m) m))

def meetPlain (c : Ctx) (js : List (Nat × HashMap Var St)) : Option (HashMap Var St) :=
  match cutDropped c ((js.head?.map (·.2.size)).getD 0 + 1) js with
  | none => js.head?.map fun (n0, m0) => m0.fold (init := {}) fun acc x _ => acc.insert x (.sh { id := .join, node := n0, what := "join point" })
  | some [] => none
  | some [(_, m)] => some m
  | some ((n0, m0) :: rest) =>
    some <| m0.fold (init := m0) fun acc x s0 =>
      if (s0 matches .sh _) && rest.all (fun (_, m) => m[x]?.all (· matches .sh _)) then acc else
      let r := rest.foldl (fun a (nb, mb) => match mb[x]? with
        | some b => meetSt c x (a, n0) (b, nb)
        | none => a) s0
      acc.insert x r

def settled (c : Ctx) (m : HashMap Var St) : St → Bool
  | .uniq _ fs => St.wfL fs
  | .pend p i sx xs _ => match m.get? p with
    | some (.uniq sp ps) | some (.pend _ _ sp ps _) => match entryOf (c.tags.get? p) sp ps i with
      | some (sc, cs) => sc == sx && St.eqbL c.inferWidth.isNone cs xs
      | none => false
    | _ => true
  | .sh _ => true

def unsettled (c : Ctx) (m : HashMap Var St) : List Var :=
  m.fold (init := []) fun acc x s => if settled c m s then acc else x :: acc

def hasChild (x : Var) (m : HashMap Var St) : Bool :=
  m.fold (init := false) fun b _ v => b || match v with
    | .pend q _ _ _ _ => q == x
    | _ => false

def allShared (n : Nat) (m : HashMap Var St) : HashMap Var St :=
  m.fold (init := {}) fun acc x _ => acc.insert x (.sh { id := .join, node := n, what := "join point" })

def settle (c : Ctx) (n : Nat) (keep : Var → Bool) : Nat → HashMap Var St → HashMap Var St
  | 0, m => allShared n m
  | fuel + 1, m =>
    let xs := unsettled c m
    if xs.isEmpty then m else
    if xs.any (fun x => match m.get? x with | some (.pend ..) => false | _ => true) then allShared n m else
    let dead := xs.filter fun x => !keep x && !hasChild x m
    if !dead.isEmpty then settle c n keep fuel (dead.foldl (·.erase ·) m) else
    settle c n keep fuel (xs.foldl (fun m x => match m.get? x with
      | some (.pend ..) => secondRef c n { id := .join, node := n, what := reason!"{nm c x} is a field of a value whose state after the join point says something else of that field", arg := nm c x } x m
      | _ => m) m)

def meetMaps (c : Ctx) (keep : Var → Bool) (js : List (Nat × HashMap Var St)) : Option (HashMap Var St) :=
  (meetPlain c js).map fun m => settle c ((js.head?.map (·.1)).getD 0) keep (m.size + 1) m

def Rules.meet (R : Rules) (c : Ctx) (keep : Var → Bool) (js : List (Nat × HashMap Var St)) : Option (HashMap Var St) :=
  if R.joinCut then meetMaps c keep js else js.head?.map (·.2)

end Hpl.Unique
