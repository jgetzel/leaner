import Leaner.Annot.Expect
import Hpl.Pass.Nest
import Hpl.Driver.RepReport

open Hpl

namespace NestKeysIr

@[expect elab]
def array (k : Ty.Lean) := Ty.Lean.app ``Array [] [k]
def elements := array (.const ``Int8)
def poly := array .anyTy
def packed (k : Ty.Lean) := Place.TL.stated k (.arr .u8)
def boxed := Place.TL.stated poly .obj
def fast := Made.name .fast `dispatch

def worker : Decl :=
  { name := fast, made := [(`dispatch, .fast)], formals := [{ x := 0, tl := boxed }, { x := 1, tl := .bool }], ret := boxed
    body := .cases 1 [(0, .ret 0)] (some (.let 2 boxed false (.call fast [0, 1]) (.ret 2))) }

def dispatcher (src : Ty.Lean) : Decl :=
  let plan : Conversion := { Conversion.coerce poly (.arr .u8) .obj (.arg fast 0) none with src := ⟨src, .arr .u8⟩ }
  { name := `dispatch, formals := [{ x := 0, tl := packed poly }, { x := 3, tl := .bool }], ret := boxed
    body := .let 1 boxed false (.conv (.ofPlan plan) 0) <|
      .let 2 boxed false (.call fast [1, 3]) (.ret 2) }

def caller (joined : Bool) : Decl :=
  let k := Code.let 3 boxed false (.call `dispatch [if joined then 2 else 1, 0]) <|
    .cases 0 [(0, .ret 3)] (some (.let 4 boxed false (.call `outer [0, 1]) (.ret 4)))
  { name := `outer, formals := [{ x := 0, tl := .bool }, { x := 1, tl := packed elements }], ret := boxed
    body := if joined then .jp 0 [(2, packed elements)] {} k (.jmp 0 [1]) else k }

def events (joined : Bool) (src : Ty.Lean) : List Rep.Event :=
  let p := (Nest.program { decls := [caller joined, dispatcher src, worker] }).1
  p.decls.take 1 |>.flatMap (Rep.events (.of p))

def checked (joined : Bool) : Bool :=
  match events joined poly with
  | [e] => !e.stale && e.plan.edge == .arg fast 0 && e.plan.src.key == elements &&
    e.plan.dst.key == poly && e.uses.any (·.edge matches .join _ 0)
  | _ => false

#guard checked false
#guard checked true
#guard (events false (array .u8Ty)).map (fun e => (e.stale, e.plan.src.key)) == [(false, elements)]

def generic := Ty.Lean.app ``Option [] [.anyTy]
def concrete := Ty.Lean.app ``Option [] [.const ``Int8]

def nodeSource (src : Ty.Lean) : Option Ty.Lean :=
  let node : Conv := { src := .sum (.lean generic), dst := .obj, edge := some .ret }
  let out := Place.TL.stated generic .obj
  let d : Decl := { name := `node, formals := [{ x := 0, tl := .stated src (.sum (.lean generic)) }], ret := out
                    body := .let 1 out false (.conv node (.of 0)) (.ret 1) }
  match Rep.events (.of { decls := [d] }) d with
  | [e] => some e.plan.src.key
  | _ => none

#guard nodeSource concrete == some concrete
#guard nodeSource generic == some generic

end NestKeysIr
