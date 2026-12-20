import Leaner.Annot.Expect
import Hpl.Driver.Explain
import Hpl.Pass.Inline
import Hpl.Pass.Unbox.Hints
import Hpl.Pass.Layout
open Gear

open Hpl

@[expect elab]
def obj : Place.TL := .internal

def fn (name : Lean.Name) (body : Code) : Decl :=
  { name, formals := [{ x := 0, tl := obj }], ret := obj, body }

def chain (es : List Expr) : Code :=
  es.zipIdx.foldr (fun (e, i) k => .let (i + 1) obj false e k) (.ret 0)

def checkGraph (mask : Nat) : Bool :=
  let nodes := [0, 1, 2]
  let decls := nodes.map fun i =>
    let es := nodes.filter fun j => mask.testBit (3 * i + j)
    fn (.num `fn i) (chain (es.map fun j => .call (.num `fn j) [0]))
  let p : Program := { decls }
  let graph := p.callGraph
  let recs := Inline.recursive p
  p.decls.all fun d => recs.contains d.name == (Graph.reach graph (graph.getD d.name [])).contains d.name

#guard (List.range 512).all checkGraph

def sized (name : Lean.Name) (nodes : Nat) : Decl :=
  fn name (chain (List.replicate (nodes - 1) (.ctor 0 1 0 0 [(.obj 0, 0)])))

def fan (name target : Lean.Name) : Decl :=
  fn name (chain (List.replicate 8 (.call target [0])))

def growth : Bool := Id.run do
  let p : Program := { decls := [
    fan `large `big, fan `small `tiny, sized `big 120, sized `tiny 40,
    fn `self (chain [.call `self [0]]), { fn `cold (chain [.call `tiny [0]]) with cold := true }] }
  let a := Inline.plan p (fun _ => false)
  let (q, log) := Inline.program p (fun _ => false)
  let (_, lib) := Inline.program p (fun _ => false) (growth := false)
  let sites := (Array.replicate 8 "inline\tlarge\tbig\tkept\tsize=120>40") ++
    #["inline\tself\tself\tkept\trecursive", "inline\tcold\ttiny\tkept\tthe caller is cold"]
  let cuts := #["inline-grown\ttiny\tfor=small\texpanded=329>320\tany", "inline-grown\tbig\tfor=large\texpanded=969>960\tloop"]
  return Layout.wtProgram p && Layout.wtProgram q && q.decls.map (·.name) == p.decls.map (·.name) &&
    a.ordinary.cuts == #[(`tiny, `small, 329)] && a.loops.cuts == #[(`big, `large, 969)] &&
    !a.ordinary.candidates.contains `tiny && a.loops.candidates.contains `tiny &&
    !a.loops.candidates.contains `big && a.reason true `big == none &&
    Explain.eventLines (.inline .main log) == sites ++ cuts && Explain.eventLines (.inline .libcall lib) == sites

#guard growth

#guard
  let d := fn `target (chain (List.replicate Inline.threshold (.var 0) ++ [.lit .erased]))
  let p : Program := { decls := [d] }
  (Inline.candidates p (fun _ => false)).contains d.name

def closureBudget : Bool := Id.run do
  let p : Program := { decls := [
    fn `caller (chain [.pap `target "target" 1 [], .call `target [0]]), sized `target 80 ] }
  let (_, main) := Inline.program p (fun _ => false)
  let (q, late) := Inline.program p (fun _ => false) (clo := true)
  return Layout.wtProgram p && Layout.wtProgram q && q.decls.head!.body.callees.isEmpty && q.decls.head!.body.paps.isEmpty &&
    !(Inline.candidates p (fun _ => false)).contains `target && (Inline.candidates p (fun _ => false) (clo := true)).contains `target &&
    Explain.eventLines (.inline .main main) == #["inline\tcaller\ttarget\tkept\tsize=80>40"] &&
    Explain.eventLines (.inline .late late) == #["inline\tcaller\ttarget\tinlined\tsize=80"]

#guard closureBudget

def updateHead (f : Lean.Name) (elem : Ty.Lean) (out : Place.TL) : Decl :=
  let a := Place.TL.stated (.app ``Array [] [elem]) .obj
  let args (buffer value : Operand) : List Operand :=
    if f == ``Array.set! then [4, buffer, 2, value] else [4, buffer, 2, value, 4]
  { name := `step, formals := [{ x := 0, tl := a }, { x := 1, tl := a }, { x := 2, tl := if f == ``Array.uset then .usize else .nat }], ret := a
    body := .let 4 obj false (.lit .erased) <|
      .let 5 .nat false (.lit (.nat 0)) <|
      .let 6 a false (.prim f (args 0 5)) <|
      .let 7 out false (.call `make []) <|
      .let 8 a false (.prim f (args 6 7)) (.ret 8) }

#guard [``Array.uset, ``Array.set, ``Array.set!].all fun f =>
  let mixed := updateHead f .anyTy .u32
  let typed := updateHead f .u64Ty .u64
  (Inline.blocked (fun _ => false) {} mixed).isSome && (Inline.blocked (fun _ => false) {} typed).isNone

#guard (Inline.blocked (fun _ => true) {} (updateHead ``Array.set .u64Ty .u64)) == some "@[noinline]"

#guard
  let source := sized `target 2
  let refined := { source with name := `refined, made := [(source.name, .refined)] }
  let derived := { refined with name := `derived, made := (refined.name, .other "copy") :: refined.made }
  let p : Program := { decls := [refined, derived] }
  let plain := Inline.candidates p (fun _ => false)
  let noinline := Inline.candidates p (· == source.name)
  [refined, derived].all fun d => plain.contains d.name && !noinline.contains d.name
