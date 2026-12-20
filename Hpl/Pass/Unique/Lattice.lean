module

public import Hpl.Pass.UniqueTypes

public section

namespace Hpl.Unique

open Std

def spineMeet (a b : Option Spine) : Option Spine :=
  match a, b with
  | some [], some r | some r, some [] => some r
  | some r, some r' => if r == r' then some r else none
  | _, _ => none

def nullary (sp : Option Spine) : Bool := sp == some []

mutual
def sig : St → String
  | .uniq (some []) _ => "u"
  | .uniq sp fs =>
    let sp := if sp.any (!·.isEmpty) then "*" else ""
    match fs with
    | [] => "u" ++ sp
    | fs => "u(" ++ ",".intercalate (sigL fs) ++ ")" ++ sp
  | .pend .. => "p"
  | .sh _ => "s"
def sigL : List (Nat × St) → List String
  | [] => []
  | (i, s) :: r => s!"{i}:{sig s}" :: sigL r
end

def shUnknown : St := .sh { id := .call, node := 0, what := "not known to be unique" }

def top : St := .uniq (some []) []

def spineCut (sp : Option Spine) (a b : List (Nat × St)) : List (Nat × St) :=
  match sp with
  | none => []
  | some r =>
    let slots := r.flatMap (·.2)
    let one (x y : List (Nat × St)) : List (Nat × St) := x.filterMap fun (i, s) =>
      if !slots.contains i || (y.lookup i).isSome || spineOk r s then none else
      some (i, match s with | .sh o => St.sh o | _ => shUnknown)
    one a b ++ one b a

def keyFirst : List (Nat × St) → List (Nat × St)
  | [] => []
  | e :: r => e :: (keyFirst r).filter (·.1 != e.1)

def mergeCuts (a b : List (Nat × St)) : List (Nat × St) :=
  if a.isEmpty then b else
  let added := b.filter fun (i, _) => (a.lookup i).isNone
  if added.isEmpty then a else a ++ added

mutual
def meetU : St → St → St
  | .uniq sa a, .uniq sb b =>
    if nullary sa && nullary sb then .uniq sa (mergeCuts a b) else
    if nullary sa then .uniq sb b else if nullary sb then .uniq sa a else
    let sp := spineMeet sa sb
    .uniq sp (meetUL a b ++ spineCut sp a b)
  | .uniq .., .pend .. | .uniq .., .sh _ | .pend .., _ | .sh _, _ => shUnknown
def meetUL : List (Nat × St) → List (Nat × St) → List (Nat × St)
  | [], _ => []
  | (i, x) :: r, b => match b.lookup i with
    | some y => (i, meetU x y) :: meetUL r b
    | none => meetUL r b
end

def truncWith (inferring : Bool) : Nat → St → St
  | 0, .uniq sp fs =>
    .uniq sp (if inferring && nullary sp then fs.filter (·.2 matches .sh _) else spineCut sp fs [])
  | d + 1, .uniq sp fs => .uniq sp (fs.map fun f => (f.1, truncWith inferring d f.2))
  | _, s => s

def trunc : Nat → St → St := truncWith false

def uniqSp (rec : Spine) : St := if rec.isEmpty then .uniq none [] else spineSt rec

def cell (cs : List Bool) (o : St) (sp : List (List (Nat × List Nat)) := []) : St :=
  let u (b : Bool) (i : Nat) := if b then uniqSp (sp.getD i []) else o
  match cs with
  | [] | [_] => .uniq none []
  | [a, b] => .uniq none [(0, u a 0), (1, u b 1)]
  | a :: rest => .uniq none [(0, u a 0), (1, if rest.any id then cell rest o sp.tail else o)]

def modeSt (m : Mode) (o : St) : St :=
  if m.unique || !m.fields.isEmpty then
    let sp := match uniqSp (if m.unique then m.spine.headD [] else []) with | .uniq sp _ => sp | _ => none
    .uniq sp (m.fields.map (fun i => (i, .uniq none [])))
  else if m.comps.any id then cell m.comps o m.spine else o

mutual
def St.erase : St → St
  | .uniq sp fs => .uniq sp (St.eraseL fs)
  | .pend p i sp fs _ => .pend p i sp (St.eraseL fs) default
  | .sh _ => .sh default
def St.eraseL : List (Nat × St) → List (Nat × St)
  | [] => []
  | (i, s) :: r => (i, s.erase) :: St.eraseL r
end

mutual
private def St.eqbWith (origins : Bool) : St → St → Bool
  | .uniq sa a, .uniq sb b => sa == sb && St.eqbL origins a b
  | .pend p i sa a o, .pend q j sb b o' => p == q && i == j && sa == sb && St.eqbL origins a b && (!origins || o.same o')
  | .sh o, .sh o' => !origins || o.same o'
  | _, _ => false
def St.eqbL (origins : Bool) : List (Nat × St) → List (Nat × St) → Bool
  | [], [] => true
  | f :: r, g :: r' => f.1 == g.1 && St.eqbWith origins f.2 g.2 && St.eqbL origins r r'
  | _, _ => false
end

def St.eqb : St → St → Bool := St.eqbWith true

mutual
def St.wfE : St → Bool
  | .uniq _ gs => St.wfL gs
  | .sh _ => true
  | .pend .. => false
def St.wfL : List (Nat × St) → Bool
  | [] => true
  | f :: r => !r.any (·.1 == f.1) && St.wfE f.2 && St.wfL r
end

def entryOf (tg : Option Nat) (sp : Option Spine) (ps : List (Nat × St)) (i : Nat) : Option (Option Spine × List (Nat × St)) :=
  match ps.lookup i with
  | some (.uniq sc cs) => some (sc, cs)
  | some _ => none
  | none => match sp with
    | some r => if recSlot r tg i then some (some r, []) else none
    | none => none

def shapeSlots : List Nat → String
  | [] => "]"
  | r :: rs => toString r ++ ";" ++ shapeSlots rs

def shapeRec : Spine → String
  | [] => ""
  | (c, rs) :: rec => toString c ++ "[" ++ shapeSlots rs ++ shapeRec rec

def shapeSp : Option Spine → String
  | none => ""
  | some rec => "*" ++ shapeRec rec

mutual
def shape : St → String
  | .uniq sp fs => "u" ++ shapeSp sp ++ "(" ++ ",".intercalate (shapeL fs) ++ ")"
  | .pend p i sp fs _ => s!"p{p}.{i}" ++ shapeSp sp ++ "(" ++ ",".intercalate (shapeL fs) ++ ")"
  | .sh _ => "s"
def shapeL : List (Nat × St) → List String
  | [] => []
  | (i, s) :: r => s!"{i}:{shape s}" :: shapeL r
end

end Hpl.Unique
