import Leaner.Annot.Expect
import Hpl.Pass.CallPat
import Hpl.Pass.Closure
import Hpl.Pass.ClosureGuard
import Hpl.Pass.Inline
import Hpl.Pass.Layout
import Hpl.Pass.Redirect
import Hpl.Pass.Take
import Hpl.Driver.Miss
import Hpl.Driver.Explain

open Hpl

@[expect elab]
def obj : Place.TL := .internal

private def extractPrim : Lean.Name := `Array.extract._redArg

def runPass {In Out : Type} {a b : Phase} (pass : Pipeline.Pass In Out a b) (i : In) (p : Program) (unbox := false) :
    Option (Program × Out × Array Pipeline.Item) := do
  let cfg : Pipeline.Cfg := {
    unbox, facts := {}, lib := .empty,
    pre := { fexts := [], vexts := [], hexts := [], bexts := [], planar := [], lateCopies := [(extractPrim, `copy)] } }
  let (.ok (.out q, o), log) := pass.step cfg {} i p | none
  return (q, o, log)

def lines (log : Array Pipeline.Item) := log.flatMap fun
  | .events es => Explain.eventLines es
  | .lines ls => ls
  | _ => #[]

#guard Pipeline.Passes.closure.label == "closure" && Pipeline.Passes.inlineLate.label == "inline-late" &&
  Pipeline.Passes.callpat.label == "callpat" && Pipeline.Passes.lateCallsLate.label == "libcall-late"

def unresolved (name : Lean.Name) : Decl :=
  { name, formals := [{ x := 0, tl := obj }, { x := 1, tl := obj }], ret := obj,
    body := .let 2 obj false (.var 1) (.let 3 obj false (.ap 0 [1]) (.ret 3)) }

def kept (name : Lean.Name) (flat : Bool) : Bool := Id.run do
  let p : Program := { decls := [unresolved name] }
  let some (q, late, s) := runPass Pipeline.Passes.closure () p flat | return false
  let some (r, (), t) := runPass Pipeline.Passes.inlineLate late q flat | return false
  let logs := #[s!"closure\t{name}\tx_3\t?\tkept\tclosure not built in this function"]
  let logs := if flat then logs.push s!"closure\t{name}\tx_3\t?\tflat\tsig=0 args=1" else logs
  return Layout.wtProgram p && Layout.wtProgram q && !late && lines s == logs && lines t == #[] &&
    reprStr q.decls.head!.body == reprStr r.decls.head!.body &&
    (if flat then q.decls.head!.body.nodeCount > 3 else reprStr q.decls.head!.body == reprStr p.decls.head!.body)

#guard [`ordinary, `direct, `guarded, `flat, `kept].all fun n => kept n false && kept n true

def target : Decl := { name := `target, formals := [{ x := 0, tl := obj }], ret := obj, body := .ret 0 }

def use (name : Lean.Name) (annotated : Bool) : Decl :=
  { name, formals := [{ x := 0, tl := obj }, { x := 1, tl := obj }], ret := obj, noAlloc := annotated, body := .let 2 obj false (.ap 0 [1]) (.ret 2) }

def caller (name : Lean.Name) (e : Expr) : Decl :=
  { name, formals := [{ x := 0, tl := obj }], ret := obj, body := .let 1 obj false (.var 0) <|
    .let 2 obj false (.pap `target "target" 1 []) (.let 3 obj false e (.ret 3)) }

def knownCandidate (domain : Ty.Lean) : Program :=
  let callback : Place.TL := .stated (.arrow .natTy .natTy) .obj
  let callee : Decl := { target with formals := [{ x := 0, tl := .nat }], ret := .nat }
  let apply : Decl := {
    name := `use, formals := [{ x := 0, tl := .stated (.arrow domain .natTy) .obj }, { x := 1, tl := .nat }],
    ret := .nat, body := .let 2 .nat false (.ap 0 [1]) (.ret 2) }
  let site : Decl := {
    name := `caller, formals := [{ x := 0, tl := .nat }], ret := .nat,
    body := .let 2 callback false (.pap `target "target" 1 []) (.let 3 .nat false (.call `use [2,0]) (.ret 3)) }
  { decls := [site, apply, callee] }

def success (guarded : Bool) : Bool := Id.run do
  let p : Program := if guarded then knownCandidate .natTy else { decls := [caller `caller (.ap 2 [0]), target] }
  let some (q, late, s) := runPass Pipeline.Passes.closure () p | return false
  let line := if guarded then "closure\tuse\tx_2\ttarget\tguarded\tfixed=0 applied=1" else "closure\tcaller\tx_3\ttarget\tdirect\targs=1"
  return Layout.wtProgram p && Layout.wtProgram q && late && lines s == #[line]

#guard success true && success false

#guard match runPass Pipeline.Passes.closure () (knownCandidate .boolTy) false with
  | some (q, false, _) => q.decls[1]?.any (fun d => d.body matches .let _ _ _ (.ap ..) (.ret _))
  | _ => false

def resultGuard (ds : List Ty.Data) (declared actual : Ty.Lean) : Bool :=
  (ClosureGuard.residual? (Ty.Data.index ds) id [.natTy] [] declared ([.obj], .obj)
    1 0 (.arrow .natTy actual) (some ([.natTy], actual))).isSome

#guard Id.run do
  let result : Ty.Lean := .app `Result [] [.natTy, .anyTy]
  let sum : Ty.Data := { head := `Result, arity := 2, ctors := [[], [(.obj 0, .var 0)]] }
  let stored : List (List (Slot × Ty.Lean)) := [[], [(.obj 0, .var 1)]]
  return resultGuard [sum] result result && !resultGuard [] result result &&
    !resultGuard [sum] result (.app `Result [] [.boolTy, .anyTy]) &&
    !resultGuard [sum] (.var 0) result &&
    [stored, stored.reverse, stored.drop 1].all fun cs => !resultGuard [{ sum with ctors := cs }] result result

def patternKept (name g : Lean.Name) : Bool := Id.run do
  let d := caller name (.call g [2,0])
  let p : Program := { decls := [d, use g true, target] }
  let some (q, _, s) := runPass Pipeline.Passes.callpat () p | return false
  let some (Pipeline.Item.events (.callpat es)) := s[0]? | return false
  let some m := (es.filterMap (Miss.ofCallPat id id))[0]? | return false
  return reprStr q.decls.head!.body == reprStr d.body && m.reason == .callpatAnnotated && m.subject == s!"x_3,{g}" &&
    lines s == #[s!"callpat\t{name}\tx_3\t{g}\tkept\tannotated function\tpattern=pap(target/1);-"]

#guard [`ordinary, `specialised, `kept, `none].all fun n => patternKept n `use && patternKept `caller n

def redirected (name : Lean.Name) (send : Bool) : Bool := Id.run do
  let d : Decl := {
    name
    formals := [{ x := 0, tl := obj }, { x := 1, tl := .nat }, { x := 2, tl := .nat }]
    ret := obj
    body := .let 3 obj false (.prim extractPrim [0, 1, 2]) (.ret 3) }
  let p : Program := { decls := if send then [d, { d with name := `copy, body := .ret 0 }] else [d] }
  let some (q, sent, s) := runPass Pipeline.Passes.lateCallsLate () p | return false
  let some (.events (.redirect _)) := s[0]? | return false
  let outcome := if send then "sent\t1\tcopy" else "kept\t1\tno copy in the program"
  return sent == send && (q.decls.head!.body.callees.contains `copy == send) &&
    lines s == #[s!"libcall\t{name}\tArray.extract._redArg\t{outcome}"]

#guard [`ordinary, `sent].all fun n => redirected n true && redirected n false

def ext (name : Lean.Name) (sym : String) : ExtFn := { name, kind := .standard sym, params := [], ret := .obj }

def takeCase (name : Lean.Name) (take : Bool) : Bool := Id.run do
  let value := if take then 4 else 1
  let d : Decl := {
    name, formals := [{ x := 0, tl := obj }, { x := 1, tl := obj }, { x := 2, tl := obj }], ret := obj,
    body := .let 3 obj false (.prim `Array.getInternal [0,1,2,0]) <|
      .let 4 obj false (.call `consume [3]) (.let 5 obj false (.prim `Array.set [0,1,2,.of value,0]) (.ret 5)) }
  let p : Program := { decls := [d], exts := [ext `Array.getInternal "lean_array_fget", ext `Array.set "lean_array_fset"] }
  let (q, log) := Take.program p [ext `Array.size "lean_array_get_size", ext `Array.uset "lean_array_uset"] (fun _ => false)
  let line := if take then "taken\tarray=x_1\tjps=0\treads=0" else "kept\tarray=x_1\tx_5 uses the array twice"
  return q.exts.length == (if take then 4 else 2) && (q.decls.head!.body.nodeCount > d.body.nodeCount) == take &&
    Explain.eventLines (.take log) == #[s!"take\t{name}\tx_3\t{line}"]

#guard [`ordinary, `taken].all fun n => takeCase n true && takeCase n false
#guard (Miss.ofClosure id (.site `direct 3 (.kept none .unknown))).isNone
#guard (Miss.ofClosure id (.site `caller 3 (.direct `kept 1))).isNone
#guard (Miss.ofClosure id (.site `caller 3 (.kept (some `none) .notCompiled))).any fun m =>
  m.reason == .closureNotCompiled && m.subject == "x_3,none"

def specialised : Bool := Id.run do
  let d := caller `first (.call `use [2,0])
  let last := caller `last (.call `kept [2,0])
  let p : Program := { decls := [d, { d with name := `second }, last, use `use false, use `kept true, target] }
  let some (q, _, s) := runPass Pipeline.Passes.callpat () p | return false
  let some (Pipeline.Item.events (.callpat es)) := s[0]? | return false
  let outcomeOf (n : Lean.Name) := (es.find? (·.caller == n)).map (·.outcome)
  let some (CallPat.Outcome.specialised copy) := outcomeOf `first | return false
  let some (CallPat.Outcome.specialised other) := outcomeOf `second | return false
  return q.decls.length == p.decls.length + 1 && copy == other && (q.decls.take 2).all (fun a => a.body.callees == [copy]) &&
    q.decls[2]?.any (fun a => reprStr a.body == reprStr last.body) && (es.filterMap (Miss.ofCallPat id id)).size == 1

#guard specialised
