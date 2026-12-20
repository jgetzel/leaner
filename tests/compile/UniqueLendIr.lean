import Leaner.Annot.Expect
import Hpl.Pass.Unique.Facts
import Hpl.Front.Spec.Key
import Hpl.Pass.Nest
open Hpl

@[expect elab] def arr : Ty := .arr .u64
def arrT : Place.TL := .stated (.app ``Array [] [.u64Ty]) arr
def key : SpecFacts := { uniq := [0] }
def self : Lean.Name := key.name `g

def variant (jpBody : Code) : Decl :=
  { name := self, formals := [{ x := 0, tl := arrT, mode := some { unique := true } }], ret := .internal, made := [(`g, key.made)]
    body := .jp 10 [(5, arrT)] { params := [(0, .call)] } jpBody (.jmp 10 [0]) }

def recurse : Code := .let 7 (.internal) false (.call self [0]) <| .ret 7

def broken (d : Decl) : Bool := (Unique.facts { decls := [d] }).broken.isSome

#guard !broken (variant recurse)
#guard broken (variant (.inc 5 1 <| .let 8 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 5)]) <| .dec 8 <| recurse))
#guard broken { variant recurse with body := .jp 10 [(5, arrT)] { params := [(1, .own)] } recurse (.jmp 10 [0]) }

def key2 : SpecFacts := { uniq := [0] }
def self2 : Lean.Name := key2.name `h

def backEdge : Decl :=
  { name := self2, formals := [{ x := 0, tl := arrT, mode := some { unique := true } }, { x := 1, tl := arrT, mode := some { unique := true } }, { x := 2, tl := arrT }], ret := .internal
    made := [(`h, key2.made)]
    body := .jp 10 [(5, arrT)] { params := [(0, .call)] }
      (.cases 2 [(0, .let 7 (.internal) false (.call self2 [1, 0, 2]) <| .ret 7),
                 (1, .inc 5 1 <| .let 8 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 5)]) <| .dec 8 <| .jmp 10 [1])] none)
      (.jmp 10 [0]) }

#guard broken backEdge

def natT : Place.TL := .stated (.const ``Nat) .obj
def key3 : SpecFacts := { uniq := [0] }
def self3 : Lean.Name := key3.name `n

def helper (stores : Bool) : Decl :=
  let step : Code := .let 3 (.internal) false (.call `helper [0, 1]) <| .ret 3
  { name := `helper, formals := [{ x := 0, tl := arrT, borrowed := true }, { x := 1, tl := natT }], ret := .internal
    body := .cases 1 [(0, .let 2 (.internal) false (.ctor 0 0 0 0 []) <| .ret 2)]
      (some (if stores then .inc 0 1 <| .let 4 (.internal) false (.ctor 0 1 0 0 [(.obj 0, 0)]) <| .dec 4 <| step else step)) }

def nester : Decl :=
  { name := self3, formals := [{ x := 0, tl := arrT, mode := some { unique := true } }, { x := 1, tl := natT }], ret := .internal, made := [(`n, key3.made)]
    body := .let 2 (.internal) false (.call `helper [0, 1]) <|
      .cases 1 [(0, .ret 2)] (some (.let 3 (.internal) false (.call self3 [0, 1]) <| .ret 3)) }

def nested (stores : Bool) : Program × Array String := Nest.program { decls := [nester, helper stores] }

def lendsAt (c : Code) : Bool := c.fold (fun a n => a || match n with
  | .jp _ _ jc _ _ => jc.params.any (·.2 == .call)
  | _ => false) false

def inlined (stores : Bool) : Bool :=
  let (p, log) := nested stores
  log.any (·.startsWith s!"nest\t{self3}\thelper\tinlined") && p.decls.head?.any (lendsAt ·.body)

def nestedBroken (stores : Bool) : Bool := broken ((nested stores).1.decls.head?.getD nester)

#guard inlined false && !nestedBroken false
#guard inlined true && nestedBroken true
