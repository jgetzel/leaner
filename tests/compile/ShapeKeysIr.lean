import Leaner.Annot.Expect
import Hpl.Front.Shape

open Lean Compiler.LCNF Hpl.Shape

@[expect elab] def shell (x : Expr) : Expr :=
  mkApp (mkConst ``Option) (mkApp2 (mkConst ``Except) (mkConst ``String)
    (mkForall .anonymous .default (mkConst ``Nat) x))

def nested (n : Nat) (x : Expr) : Expr :=
  (List.range n).foldl (fun t _ => shell t) x

def aliasId (i : Nat) : FVarId := ⟨.num `alias i⟩

def aliases (n : Nat) (result : Expr) : Decl .pure :=
  let body := (List.range n).foldr (fun i k =>
    let x := aliasId (i + 1)
    .let { fvarId := x, binderName := `x, type := anyExpr, value := .fvar (aliasId i) #[] } k)
    (.return (aliasId n) : Code .pure)
  { name := `aliases, levelParams := [], type := mkForall .anonymous .default anyExpr result,
    params := #[⟨aliasId 0, `x, anyExpr, false⟩], inlineAttr? := none, value := .code body }

#eval show CoreM Unit from do
  let concrete := shell (mkConst ``UInt64)
  let (xs, rs) ← infer #[aliases 127 concrete] #[]
  let vs := xs.getD `aliases {}
  unless vs.size == 128 && vs.toList.all (·.2 == concrete) && rs[`aliases]? == some concrete do
    throwError "alias chain lost its result"
  let (xs, rs) ← infer #[aliases 127 anyExpr] #[]
  unless (xs.getD `aliases {}).isEmpty && rs.isEmpty do throwError "invented result"

#eval show CoreM Unit from do
  let go : Hpl.Shape.M Unit := do
    let x ← fresh
    let y ← fresh
    let t := nested 80 x
    let u := nested 80 (mkConst ``UInt64)
    unless (← resolve t) == nested 80 anyExpr do throwError "unbound shape changed"
    unify x y
    unify y (mkConst ``UInt64)
    unless (← resolve t) == u && !(← check t u) do throwError "nested result lost"
    let v := nested 80 (mkConst ``Int64)
    unless (← check t v) && (← resolve t) == nested 80 anyExpr && (← resolve y) == anyExpr do
      throwError "deep conflict left a concrete shape"
    unless !(← check t v) do throwError "poison did not settle"
    let z ← fresh
    unify z (shell z)
    unless (← resolve z) == anyExpr do throwError "accepted recursive shape"
  go.run' {}

#eval show CoreM Unit from do
  let go (rev : Bool) : Hpl.Shape.M Unit := do
    let xs ← (List.range 81).mapM fun _ => fresh
    let leaf := mkConst ``String
    let pair := fun a => mkApp2 (mkConst ``Prod) a a
    let some root := xs.head? | throwError "missing root"
    let some last := xs.getLast? | throwError "missing leaf"
    let edges := (xs.zip (xs.drop 1)).map (fun (x, y) => (x, pair y)) ++ [(last, leaf)]
    for (x, y) in (if rev then edges.reverse else edges) do unify x y
    let mut term ← resolve root
    unify term term
    unify root term
    unless !(← check root term) do throwError "matching shared shapes conflict"
    for _ in [:80] do
      let .app (.app (.const ``Prod _) a) b := term | throwError "lost shared subtree"
      unless a == b do throwError "inconsistent shared subtrees"
      term := b
    unless term == leaf do throwError "wrong shared leaf"
  for rev in [false, true] do (go rev).run' {}
