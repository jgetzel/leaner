import Hpl.Pass.RcCheck
import Hpl.Pass.JpOwnership
import Hpl.Pass.RC
open Hpl

def own (ct : JpContract) : Decl :=
  { name := `own, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .jp 1 [(3, .internal)] ct (.dec 3 <| .ret 1) <| .jmp 1 [0] }

def lent (ct : JpContract) : Decl :=
  { name := `lent, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal, borrowed := true }], ret := .internal,
    body := .let 2 (.internal) false (.proj (.obj 0) 0) <|
      .jp 1 [(3, .internal)] ct (.inc 3 1 <| .dec 0 <| .ret 3) <| .jmp 1 [2] }

def two (ct : JpContract) : Decl :=
  { name := `two, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .jp 1 [(3, .internal)] ct (.dec 3 <| .ret 1) <|
      .cases 1 [(0, .inc 0 1 <| .dec 0 <| .jmp 1 [0])] (some (.jmp 1 [0])) }

def dead (ct : JpContract) : Decl :=
  { name := `dead, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .jp 1 [(3, .internal)] ct
      (.dec 3 <| .let 4 (.internal) false (.proj (.obj 0) 1) <| .inc 4 1 <| .ret 4) <| .dec 1 <| .jmp 1 [0] }

def paired (ct : JpContract) : Decl :=
  { name := `paired, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 .internal false (.proj (.obj 0) 0) <|
      .jp 1 [(2, .internal), (3, .internal)] ct (.inc 3 1 <| .dec 2 <| .ret 3) <| .jmp 1 [0, 1] }

def declared (f : JpContract → Decl) (counts : List Nat := [1]) : Option JpContract :=
  match RC.program { value := { decls := [f (.ofCounts counts)] } } with
  | .ok (p, _) => p.decls.head?.bind fun d => (JpOwnership.contracts d.body).head?
  | .error _ => none

def ok (d : Decl) : Bool :=
  match RcCheck.check (RcCheck.cxOf { decls := [d] }) d with
  | .ok () => true
  | .error _ => false

def f1 : List (Var × List (List Nat × Nat)) := [(1, [([], 1)])]
def f0 : List (Var × List (List Nat × Nat)) := [(0, [([], 1)])]

#guard !(RcCheck.program { decls := [own (.ofCounts [1])] }).isEmpty
#guard declared lent [0] == some { params := [(0, .lent [0])], free := f0 }
#guard declared paired [1, 0] == some { params := [(1, .own), (0, .lent [2])] }
#guard ok (paired { params := [(1, .own), (0, .lent [2])] })
#guard !ok (paired (.ofCounts [1, 0]))
#guard declared own == some { params := [(1, .own)], free := f1 }
#guard declared two == some { params := [(1, .own)], free := f1 }
#guard ok (own { params := [(1, .own)], free := f1 })
#guard !ok (own { params := [(0, .call)], free := f1 })
#guard !ok (own { params := [(2, .own)], free := f1 })
#guard !ok (own { params := [(1, .imm)], free := f1 })
#guard !ok (own { params := [(1, .lent [1])], free := f1 })
#guard !ok (own { params := [(1, .own)] })
#guard !ok (own { params := [(1, .own)], free := [(1, [([], 2)])] })
#guard !ok (own { params := [(1, .own)], free := f1, smalls := [3] })
#guard !ok (own { params := [(1, .own)], free := f1, smalls := [1] })
#guard !ok (own { params := [(1, .own)], free := f1 ++ [(9, [([], 1)])] })
#guard !ok (own { params := [(1, .own)], free := [(1, [([], 1), ([], 1)])] })
#guard !ok (own { params := [(1, .own)], free := [(1, [([0], 1)])] })
#guard !ok (own { params := [(1, .own)], free := f1, smalls := [9] })
#guard !ok (lent { params := [(0, .lent [0, 9])], free := f0 })
#guard !ok (dead { params := [(1, .own)], free := [(1, [])] })
#guard !ok (dead { params := [(1, .own)], free := [(1, [([], 0)])] })
#guard !ok (dead { params := [(1, .own)] })
#guard !ok (own {})
#guard !ok (own { params := [(1, .own), (1, .own)], free := f1 })
#guard ok (two { params := [(1, .own)], free := f1 })
#guard !ok (two { params := [(2, .own)], free := f1 })
#guard ok (lent { params := [(0, .lent [0])], free := f0 })
#guard !ok (lent { params := [(0, .lent [1])], free := f0 })
#guard !ok (lent { params := [(0, .lent [])], free := f0 })
#guard !ok (lent { params := [(0, .call)], free := f0 })
#guard !ok (lent { params := [(0, .lent [0])] })
#guard !ok (own { params := [(1, .own)], free := f1 ++ f1 })
#guard !ok (own { params := [(1, .own)], free := [(1, [([], 2)])] ++ f1 })
#guard !ok (own { params := [(1, .own)], free := f1 ++ [(1, [([], 2)])] })

def closed : Decl :=
  { name := `closed, formals := [], once := true, ret := .internal,
    body := .let 0 .internal false (.lit (.str "closed")) (.ret 0) }

def closedBorrow : Decl :=
  { name := `closedBorrow, formals := [], ret := .internal,
    body := .let 0 .internal false (.call `closed []) <|
      .jp 1 [(1, .internal)] { params := [(0, .lent [0])], free := f0 }
        (.inc 1 1 <| .dec 0 <| .ret 1) (.jmp 1 [0]) }

#guard
  let p : Program := { decls := [closed, closedBorrow] }
  match RC.stripFrozen p with
  | .error _ => false
  | .ok q =>
    match q.decl? `closedBorrow with
    | none => false
    | some d =>
      let ordinary := q.withDecls [{ closed with once := false }, d]
      (RcCheck.check (RcCheck.cxOf p) closedBorrow).isOk &&
      (RcCheck.check (RcCheck.cxOf q (some 64)) d).isOk &&
      !(RcCheck.check (RcCheck.cxOf ordinary (some 64)) d).isOk &&
      !(RcCheck.check (RcCheck.cxOf q) d).isOk
