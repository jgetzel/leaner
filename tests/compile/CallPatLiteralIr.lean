import Leaner.Annot.Expect
import Hpl.Base.InlineLimit
import Hpl.Pass.CallPat
import Hpl.Pass.Fold
import Hpl.Pass.Layout
import Hpl.Pass.Version
open Gear

open Hpl

@[expect elab]
def loop (t : Place.TL) : Decl :=
  { name := `loop, formals := [{ x := 0, tl := t, lent := true, borrowed := true }, { x := 1, tl := .bool }], ret := t,
    body := .cases 1 [(0, .ret 0), (1, .let 2 .bool false (.lit (.bool false))
      (.let 3 t false (.call `loop [0, 2]) (.ret 3)))] none }

def caller (name : Lean.Name) (t : Place.TL) (e : Expr) : Decl :=
  { name, formals := [{ x := 0, tl := t }], ret := t,
    body := .let 1 t false e <| .let 2 t false (.var 1) <| .let 3 .bool false (.lit (.bool true)) <|
      .let 4 t false (.call `loop [2, 3]) (.ret 4) }

def specialize (p : Program) : Option Program := do
  let (.ok q, _) := (CallPat.program true p .late).run | none
  return q

def checkPatterns (t : Place.TL) (a b : Expr) (exts : List ExtFn := []) : Bool := Id.run do
  let p : Program := { exts, decls := [loop t, caller `a t a, caller `alias t a, caller `b t b, caller `generic t (.var 0)] }
  let some q := specialize p | return false
  let [_, first, other, second, generic, ca, cb] := q.decls | return false
  let check (c : Decl) (e : Expr) : Bool :=
    c.params.map (·.1) == [1] && c.borrowed.isEmpty && c.lent.isEmpty &&
      c.body.argVarsTo c.name == [[2]] && (match c.body with
        | .let 0 _ _ k _ => reprStr k == reprStr e
        | _ => false)
  return Layout.wtProgram p && Layout.wtProgram q && check ca a && check cb b &&
    first.body.callees == [ca.name] && other.body.callees == [ca.name] &&
    second.body.callees == [cb.name] && generic.body.callees == [`loop] &&
    ca.name != cb.name && (Fold.merge q (fun _ => false)).1.decls.length == q.decls.length

#guard checkPatterns .string (.lit (.str "a;\tb")) (.lit (.str "a;\nc"))
#guard checkPatterns .u64 (.lit (.int .u64 7)) (.lit (.int .u64 8))
#guard checkPatterns .string (.prim `global []) (.lit (.str "")) [{ name := `global, kind := .const "global" true, params := [], ret := .obj }]

def copiesBound : Bool := Id.run do
  let ds := (List.range (CallPat.maxCopies + 1)).map fun i => caller (.num `f i) .nat (.lit (.nat i))
  let p : Program := { decls := loop .nat :: ds }
  let some q := specialize p | return false
  return Layout.wtProgram q && q.decls.length == p.decls.length + CallPat.maxCopies &&
    q.decls[ds.length]?.any fun d => d.body.callees == [`loop]

#guard copiesBound

def noCopy (d : Decl) (e : Expr) (exts : List ExtFn := []) : Bool := Id.run do
  let p : Program := { exts, decls := [d, caller `entry d.ret e] }
  let some q := specialize p | return false
  return Layout.wtProgram p && Layout.wtProgram q && q.decls.length == p.decls.length &&
    q.decls[1]?.any fun c => c.body.callees == [d.name]

def changing : Decl :=
  { loop .string with
    body := .cases 1 [(0, .ret 0), (1, .let 2 .bool false (.lit (.bool false))
      (.let 3 .string false (.lit (.str "next")) (.let 4 .string false (.call `loop [3, 2]) (.ret 4))))] none }

#guard noCopy changing (.lit (.str "initial"))
#guard noCopy (loop .string) (.prim `read []) [{ name := `read, kind := .const "read" false, params := [], ret := .obj }]
#guard noCopy (loop .string) (.prim `load []) [{ name := `load, kind := .standard "load", params := [], ret := .obj }]
#guard noCopy (loop .string) (.lit (.str (String.ofList (List.replicate 1024 'x'))))
#guard checkPatterns .nat (.lit (.nat (2 ^ 1024))) (.lit (.nat (2 ^ 1024 + 1)))
#guard noCopy (loop .nat) (.lit (.nat (2 ^ 8192)))
#guard noCopy { loop .nat with noAlloc := true } (.lit (.nat 1))
#guard (CallPat.staticBudget Inline.loopMax (.ctor 0 (List.replicate 100 (.scalar 0)))).isNone
#guard (CallPat.staticBudget Inline.loopMax (.ctor 0 [.str "s", .ctor 1 [.scalar 2]])).isSome

def versioned (disabled : List Knob) : Option Program := do
  let p : Program := { decls := [loop .string, caller `f .string (.lit (.str "abc"))] }
  let cfg : Pipeline.Cfg := {
    facts := {}, lib := .empty, flags := { disabled },
    pre := { fexts := [], vexts := [], hexts := [], bexts := [], planar := [] } }
  let (.ok (.out q, _), _) := Pipeline.Passes.version.step cfg {} () p | none
  return q

#guard (versioned []).any fun p => Layout.wtProgram p && p.decls.length == 3
#guard (versioned [.callpat]).any fun p => Layout.wtProgram p && p.decls.length == 2
#guard (versioned [.version]).any fun p => Layout.wtProgram p && p.decls.length == 2
