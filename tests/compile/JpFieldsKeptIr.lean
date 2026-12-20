import Leaner.Annot.Expect
import Hpl.Pass.Kjp
import Hpl.Pass.RcCheck
open Hpl

@[expect elab]
def ptKey : Ty.Lean := .app ``Prod [] [.const ``PUnit, .const `S]
def pt := Place.TL.stated ptKey (.struct (.lean ptKey) (Layout.structRec 0 [(.obj 0, .obj), (.obj 1, .obj)]))
def left := Place.TL.stated (.const ``PUnit) .obj
def right := Place.TL.stated (.const `S) .obj

def jpBody : Code :=
  .let 4 right false (.field 1 3) <| .let 5 left false (.field 0 3) <| .dec 5 <|
    .let 6 .nat false (.proj (.obj 0) 4) <| .inc 6 1 <| .dec 4 <| .ret 6

def viaMk : Decl :=
  { name := `viaMk, formals := [{ x := 0, tl := left }, { x := 1, tl := right }], ret := .nat,
    body := .let 2 pt false (.mk [0, 1]) <| .jp 1 [(3, pt)] (.ofCounts [1]) jpBody <| .jmp 1 [2] }

def viaParam : Decl :=
  { name := `viaParam, formals := [{ x := 0, tl := pt }], ret := .nat,
    body := .jp 1 [(3, pt)] (.ofCounts [1]) jpBody <| .jmp 1 [0] }

def split (d : Decl) : Decl × Array String :=
  let (p, log) := Kjp.jpFields { decls := [d] }
  (p.decls.headD d, log)

def ok (d : Decl) : Bool :=
  match RcCheck.check (RcCheck.cxOf { decls := [d] }) d with
  | .ok () => true
  | .error _ => false

def decs (d : Decl) : Nat := ((toString (repr d.body)).splitOn "Code.dec").length - 1

#guard (split viaMk).2.size == 1 && (split viaParam).2.size == 1
#guard ok viaMk && ok (split viaMk).1
#guard ok viaParam && ok (split viaParam).1
#guard decs (split viaMk).1 == decs viaMk && decs (split viaParam).1 == decs viaParam

def retained (d : Decl) : Option Ty.Lean := do
  let [(1, [(_, t)])] := (split d).1.body.joins | none
  return t.key

#guard retained viaMk == some right.key && retained viaParam == some right.key


def keepSecond : Code :=
  .let 4 .nat false (.field 1 3) <| .let 5 .nat false (.field 0 3) <| .dec 5 <| .ret 4

def withAssumption (slot : Nat) (k : Code) : Decl :=
  let key := Ty.Lean.app ``Prod [] [.natTy, .natTy]
  let pair := Place.TL.stated key (.struct (.lean key) (Layout.structRec 0 [(.obj 0, .obj), (.obj 1, .obj)]))
  { name := `withAssumption, formals := [{ x := 0, tl := pair }], ret := .nat,
    body := .jp 1 [(3, pair)] (.ofCounts [1])
      (.let 7 .nat false (.field slot 3) <| .let 8 (.natWord .usize) false (.natSmall .usize 7) k)
      (.jmp 1 [0]) }

def hasSmall (d : Decl) : Bool :=
  d.body.any fun
    | .let _ t _ (.conv c _) _ => c.kind t.key == .natSmall
    | _ => false

#guard
  let d := withAssumption 0 keepSecond
  let (s, log) := split d
  ok d && ok s && log.size == 1 && !hasSmall s && decs d == decs s

#guard
  let d := withAssumption 1 keepSecond
  let (s, log) := split d
  ok d && ok s && log.size == 1 && hasSmall s && decs d == decs s

#guard (split (withAssumption 0 (.cases 8 [(0, keepSecond)] (some .unreachable)))).2.isEmpty
