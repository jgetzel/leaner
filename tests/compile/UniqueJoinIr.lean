import Leaner.Annot.Expect
import Hpl.Pass.Unique.Join

open Hpl Hpl.Unique Std

@[expect elab] def shared (n : Nat) : St := .sh (org .alias n s!"alias {n}")

def pending (p i : Nat) : St := .pend p i none [] (org .field p s!"field {i}")

def states (xs : List (Var × St)) : HashMap Var St := HashMap.ofList xs

def left : HashMap Var St := states [(0, shared 0), (1, pending 8 0), (2, pending 8 0), (3, pending 8 1), (4, shared 4)]
def right : HashMap Var St := states [(0, shared 9), (1, pending 8 1), (2, pending 9 0), (3, pending 8 1), (4, pending 8 1)]

#guard (dropped left [{}, left, {}, right]).mergeSort == [1, 2, 4]
#guard (dropped left [right, {}, left]).mergeSort == [1, 2, 4]
#guard dropped left [{}, left, {}] == []
#guard dropped left [left, states [(3, .uniq none [])]] == [3]

def ctx : Ctx :=
  let d : Decl := { name := `f, formals := [], ret := .internal, body := .unreachable }
  { toBase := Base.ofDecl { decls := [d] } d {} {}, userBorrow := [], retains := {} }

def compareMeet (js : List (Nat × HashMap Var St)) : Bool := Id.run do
  let some (n, m) := js.head? | return (meetPlain ctx js).isNone
  let some ((_, first) :: rest) := cutDropped ctx (m.size + 1) js | return false
  let some actual := meetPlain ctx js | return false
  return actual.size == first.size && first.toList.all fun (x, s) =>
    let expected := rest.foldl (fun a (k, next) => match next[x]? with
      | none => a
      | some b => meetSt ctx x (a, n) (b, k)) s
    actual[x]?.any expected.eqb

#guard compareMeet []
#guard compareMeet [(1, left)]
#guard compareMeet [(1, left), (2, {}), (3, right)]
#guard compareMeet [(4, right), (5, left), (6, states [(0, .uniq none []), (7, shared 9)])]
