import Leaner.Annot.Expect
import Hpl.Pass.Unique
open Gear

open Hpl Hpl.Unique

@[expect elab] def obj : Place.TL := .internal

def ext (erased : Bool) : ExtFn :=
  { name := `read, params := [{ ty := .obj, borrow := false, erased }], ret := .obj, kind := .standard "read" }

def one (name : Lean.Name) (body : Code) : Decl :=
  { name, formals := [{ x := 0, tl := obj, borrowed := true }], ret := obj, body }

def call (name target : Lean.Name) : Decl :=
  one name (.let 1 obj false (.proj (.obj 0) 0) (.let 2 obj false (.call target [1]) (.ret 2)))

def chain (exts : List ExtFn) : Program :=
  { exts, decls := [call `a `b, call `b `c, call `c `d,
      one `d (.let 1 obj false (.prim `read [0]) (.ret 1)), call `x `y, call `y `x] }

def reference (p : Program) : Retains :=
  let ds := p.declMap
  let step (r : Retains) : Fix.Step Retains :=
    let r' := retainsStep p ds r
    if p.decls.all (fun d => r'.getD d.name [] == r.getD d.name []) then .stop r else .next r'
  match Fix.iterate step (p.decls.foldl (fun n d => n + d.params.length) 0 + 2) {} with
  | .converged r => r
  | .fuelOut _ => p.decls.foldl (init := {}) fun m d => m.insert d.name (d.params.map fun _ => true)

def same (p : Program) := (retains p).toList == (reference p).toList

#guard same (chain [ext true, ext false])
#guard same (chain [ext false, ext true])
#guard same (chain [ext true, ext true])
#guard same (chain [ext true])
#guard same (chain [ext false])
#guard same (chain [])
#guard ((chain [ext true, ext false]).ext? `read).isNone
#guard ((chain [ext false, ext true]).ext? `read).isNone
#guard (retains (chain [ext true, ext false])).getD `a [] == [true]
#guard (retains (chain [ext false, ext true])).getD `a [] == [true]
#guard (retains (chain [ext true, ext true])).getD `a [] == [false]
#guard (retains (chain [ext true])).getD `a [] == [false]
#guard (retains (chain [ext false])).getD `a [] == [true]
#guard (retains (chain [])).getD `a [] == [true]
#guard (retains (chain [])).getD `x [] == [false]
#guard same { decls := [one `a (.ret 0), call `b `a, call `a `b, call `b `c, one `c (.ret 0)] }
#guard same { decls := [{ name := `empty, formals := [], ret := obj, body := .unreachable }] }
#guard same { decls := [] }

def body : Code :=
  .jp 7 [] {} (.let 1 obj false (.call `a [0]) (.ret 1))
    (.cases 0 [(0, .let 2 obj false (.call `b [0]) (.jmp 7 []))]
      (some (.let 3 obj false (.call `a [0]) (.ret 3))))

#guard callsOf body == [`a, `b, `a]
