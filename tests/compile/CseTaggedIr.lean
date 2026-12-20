import Leaner.Annot.Expect
import Hpl.Pass.Cse

open Hpl

@[expect elab]
def common (word : Nat) (d : Decl) : Decl :=
  let pu : Cse.Purity := { call := fun _ => true, prim := fun _ => false, const := fun _ => false, word }
  (Cse.declWith { data := [] } pu (fun _ => false) d).1

def branch (word : Nat) (a b : Place.TL) (e : Expr) : Bool := Id.run do
  let d := common word {
    name := `branch, formals := [{ x := 0, tl := a }, { x := 1, tl := .bool }], ret := b
    body := .let 2 b false e <| .cases 1 [(0, .ret 2)] (some (
      .let 3 b false e <| .let 4 b false e <| .ret 4)) }
  let .let _ _ _ _ (.cases _ _ (some (.let 3 _ _ _ (.ret x)))) := d.body | return false
  return x.var == 3

#guard branch 64 .natParam (.natWord .usize) (.natSmall .usize 0)
#guard branch 64 .usize .nat (.natBox 0)
#guard branch 32 .bool .internal (.box .bool 0)
#guard branch 64 .u32 .internal (.box .u32 0)
#guard !branch 32 .u32 .internal (.box .u32 0)
#guard !branch 64 .u64 .internal (.box .u64 0)
#guard branch 64 .internal .u8 (.unbox .u8 0)
#guard !branch 64 .internal .u64 (.unbox .u64 0)

def joinCase : Bool := Id.run do
  let e := Expr.natSmall .usize 0
  let d := common 64 {
    name := `joinCase, formals := [{ x := 0, tl := .natParam }, { x := 1, tl := .bool }], ret := .usize
    body := .let 2 (.natWord .usize) false e <| .jp 0 [] {}
      (.let 3 (.natWord .usize) false e (.ret 3))
      (.cases 1 [(0, .ret 2)] (some (.jmp 0 []))) }
  return d.body.binders.length == 2

def throughTag : Bool := Id.run do
  let e := Expr.natSmall .usize 0
  let d := common 64 {
    name := `throughTag, formals := [{ x := 0, tl := .natParam }, { x := 1, tl := .bool }], ret := .usize
    body := .let 2 (.natWord .usize) false e <| .let 3 .usize false (.call `f [2]) <|
      .cases 1 [(0, .ret 3)] (some (.let 4 (.natWord .usize) false e <| .let 5 .usize false (.call `f [4]) (.ret 5))) }
  return d.body.calls.length == 1

#guard joinCase
#guard throughTag

def literalBranch (value : Nat) : Bool := Id.run do
  let d := common 64 {
    name := `literalBranch, formals := [{ x := 0, tl := .bool }], ret := .usize
    body := .let 1 .nat false (.lit (.nat 7)) <|
      .let 2 (.natWord .usize) false (.natSmall .usize 1) <|
      .cases 0 [(0, .ret 2)] (some (
        .let 3 .nat false (.lit (.nat value)) <| .let 4 .nat false (.var 3) <|
        .let 5 (.natWord .usize) false (.natSmall .usize 4) <| .ret 5)) }
  return !d.body.any (fun c => c matches .let 5 _ _ _ _)

#guard literalBranch 7
#guard !literalBranch 8

def consumed (recCall backEdge : Bool) : Bool :=
  let done := if recCall then Code.let 6 .usize false (.call `consume [0, 1]) (.ret 6)
    else if backEdge then .jmp 0 [] else .ret 3
  let block := Code.let 2 (.natWord .usize) false (.natSmall .usize 0) <|
    .let 3 .usize false (.arith .add 2 2) <|
    .cases 1 [(0, done)] (some (.let 4 (.natWord .usize) false (.natSmall .usize 0) (.ret 4)))
  let d := common 64 {
    name := `consume, formals := [{ x := 0, tl := .natParam }, { x := 1, tl := .bool }], ret := .usize
    body := .jp 0 [] {} block (.jmp 0 []) }
  d.body.any (fun c => c matches .let 4 _ _ _ _)

#guard !consumed false false
#guard consumed true false
#guard consumed false true

def mergedSites : Option (List Boundary.Site) := Id.run do
  let siteNode (s : Boundary.Site) : Expr := match Expr.natBox 0 with
    | .conv c y => .conv { c with sites := some [s] } y
    | e => e
  let d := common 64 {
    name := `mergedSites, formals := [{ x := 0, tl := .usize }], ret := .nat
    body := .let 1 .nat false (siteNode (.externParam .obj false false)) <| .let 2 .nat false (siteNode .apArg) <|
      .let 3 .nat false (.call `f [1, 2]) (.ret 3) }
  let .let 1 _ _ (.conv c _) _ := d.body | return none
  return c.sites

#guard mergedSites == some [.externParam .obj false false, .apArg]
