import Leaner.Annot.Expect
import Hpl.Pass.Unique

open Hpl Hpl.Unique

@[expect elab] def obj : Place.TL := .internal

def cell0 : St := .uniq none [(0, .uniq none [(0, .uniq none [])])]

def seed : S :=
  { st := Std.HashMap.ofList [(0, cell0), (1, .pend 0 0 none [(0, .uniq none [])] default),
                              (2, .pend 1 0 none [] default), (3, cell0)] }

def compareWalk (body : Code) : Bool :=
  let d : Decl := { name := `f, formals := [{ x := 0, tl := obj }, { x := 1, tl := obj }, { x := 2, tl := obj }, { x := 3, tl := obj }, { x := 4, tl := .u8 }],
                    ret := obj, rmode := { unique := true }, body }
  let g : Decl := { name := `g, formals := [], ret := obj, body := .unreachable }
  let p : Program := { decls := [d, g] }
  let ctx : Ctx := { toBase := Base.ofDecl p d p.declMap {}, userBorrow := [0], retains := {},
                     inferR := ({} : Std.HashMap Lean.Name (Option St)).insert `g (some (.pend 3 0 none [] default)) }
  let a := ((go 1 body).exec ctx seed).2
  let b := ((Walk.run (plainHooks {}) 1 body).exec ctx seed).2
  let failureKey : Failure → Lean.Name × Option Nat
    | .argument g i .. => (g, some i)
    | .result g => (g, none)
  a.st.size == b.st.size && a.st.toList.all (fun (x, v) => b.st[x]?.any v.eqb) &&
    a.diags.map (·.msg) == b.diags.map (·.msg) && a.notes.map (·.msg) == b.notes.map (·.msg) &&
    a.failures.map failureKey == b.failures.map failureKey && a.seen.toList == b.seen.toList &&
    a.rets.size == b.rets.size && (a.rets.zip b.rets).all (fun (x, y) => x.eqb y)

#guard compareWalk (.inc 0 1 (.ret 1))
#guard compareWalk (.inc 2 1 (.ret 0))
#guard compareWalk (.let 5 obj false (.call `g []) (.inc 3 1 (.ret 5)))
#guard compareWalk (.let 5 obj false (.field 0 0) (.let 6 obj false (.var 5) (.ret 1)))
#guard compareWalk (.let 5 obj false (.proj (.obj 0) 0) (.jp 8 [] {} (.inc 0 1 (.ret 5)) (.jmp 8 [])))
#guard compareWalk (.cases 4 [(0, .let 5 obj false (.proj (.obj 0) 0) (.inc 0 1 (.ret 5)))]
  (some (.let 5 obj false (.proj (.obj 0) 3) (.inc 0 1 (.ret 5)))))
