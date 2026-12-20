module

public meta import Leaner.Annot.ExpectClause
public meta import Lean.Attributes
public meta import Leaner.Annot.Ext
import Lean.Exception

public meta section

open Lean

declare_syntax_cat expectClause (behavior := both)
declare_syntax_cat allocTerm (behavior := both)

syntax (name := allocTermStx) ("+" <|> "-")? (&"lean" <|> &"hpl") ((&"peak" num) <|> &"frames")? str : allocTerm

syntax (name := expectBudget) ident ppSpace num : expectClause
syntax (name := expectDecl) &"decl" : expectClause
syntax (name := expectEmitted) &"emitted" : expectClause
syntax (name := expectRun) &"run" : expectClause
syntax (name := expectFlags) &"flags" (ppSpace str)+ : expectClause
syntax (name := expectExplain) &"explain" (ppSpace str)+ (" × " num)? : expectClause
syntax (name := expectRecord) &"record" (ppSpace str)+ (" × " num)? : expectClause
syntax (name := expectC) &"c" (&" last")? (ppSpace str)+ (&" in " str)? (&" of " str)? (&" lib " str)? (&" bind " str str)? (&" every " str str)? (&" under " str)? (&" from " str)? (&" until" (ppSpace str)+)? (&" except " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? : expectClause
syntax (name := expectNoc) &"noc" (&" last")? (ppSpace str)+ (&" in " str)? (&" of " str)? (&" lib " str)? (&" bind " str str)? (&" every " str str)? (&" under " str)? (&" from " str)? (&" until" (ppSpace str)+)? (&" except " str)? : expectClause
syntax (name := expectMutant) &"mutant" ppSpace str (&" in " str)? (&" with " str)? (&" under " str)? : expectClause
syntax (name := expectSamec) &"samec" (ppSpace str (&" with " str)?)? &" under " str : expectClause
syntax (name := expectWithout) &"without" (ppSpace str)+ (&" under " str)? : expectClause
syntax (name := expectMemcap) &"memcap" num &"G" : expectClause
syntax (name := expectWithin) &"within" num &"s" : expectClause
syntax (name := expectExceeds) &"exceeds" ppSpace str (&" under " str)? &" than " str : expectClause
syntax (name := expectCounts) &"counts" ppSpace str (&" under " str)? (" = " <|> " > ") str (&" under " str)? : expectClause
syntax (name := expectSmaller) &"smaller" ppSpace num ppSpace num (&" than " str)? : expectClause
syntax (name := expectTwin) &"twin" (ppSpace str)+ (&" under " str)? : expectClause
syntax (name := expectSchema) &"schema" : expectClause
syntax (name := expectSites) &"sites" (ppSpace str)+ : expectClause
syntax (name := expectLeanlib) &"leanlib" (ppSpace str)+ : expectClause
syntax (name := expectHpli) &"hpli" : expectClause
syntax (name := expectSrc) &"src" ppSpace str : expectClause
syntax (name := expectLibflags) &"libflags" (ppSpace str)+ : expectClause
syntax (name := expectHout) &"hout" (&" last")? (ppSpace str)+ (&" of " str)? (&" lib " str)? (&" bind " str str)? (&" every " str str)? (&" under " str)? (&" from " str)? (&" until" (ppSpace str)+)? (&" except " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? (&" fails")? (&" json")? : expectClause
syntax (name := expectHerr) &"herr" (&" last")? (ppSpace str)+ (&" of " str)? (&" lib " str)? (&" bind " str str)? (&" every " str str)? (&" under " str)? (&" from " str)? (&" until" (ppSpace str)+)? (&" except " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? (&" fails")? (&" json")? : expectClause
syntax (name := expectProf) &"prof" (&" last")? (&" sum")? (ppSpace str)+ (&" under " str)? (&" from " str)? (&" until" (ppSpace str)+)? (&" except " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? (&" json")? : expectClause
syntax (name := expectTrace) &"trace" (&" last")? (ppSpace str)+ (&" under " str)? (&" from " str)? (&" until" (ppSpace str)+)? (&" except " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? (&" json")? : expectClause
syntax (name := expectOut) &"out" (&" last")? (ppSpace str)+ (&" under " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? : expectClause
syntax (name := expectErr) &"err" (&" last")? (ppSpace str)+ (&" under " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? : expectClause
syntax (name := expectExec) &"exec" (&" args" (ppSpace str)+)? (&" stdin " str)? (&" env" (ppSpace str)+)? (&" exit " num)? (&" out" (ppSpace str)+)? (&" err" (ppSpace str)+)? (&" stderr" (ppSpace str)+)? (&" stack " num)? : expectClause
syntax (name := expectCflags) &"cflags" (ppSpace str)+ (&" err" (ppSpace str)+)? (&" paranoid")? : expectClause
syntax (name := expectObj) &"obj" ppSpace str (&" tool " str)? (&" under " str)? : expectClause
syntax (name := expectNoobj) &"noobj" ppSpace str (&" tool " str)? (&" under " str)? : expectClause
syntax (name := expectElab) &"elab" : expectClause
syntax (name := expectScript) &"script" (ppSpace str)* : expectClause
syntax (name := expectMsg) &"msg" (&" last")? (ppSpace str)+ ((" × " <|> " ≥ " <|> " ≤ ") num)? : expectClause
syntax (name := expectFail) &"fail" (ppSpace str)+ : expectClause
syntax (name := expectSh) &"sh" ppSpace str : expectClause
syntax (name := expectIgnore) &"ignore" (ppSpace str)+ : expectClause
syntax (name := expectVariant) &"variant" (ppSpace str)+ (&" ignoring " str)? (&" exit " num)? : expectClause
syntax (name := expectCmd) &"cmd" (ppSpace str)+ (&" exit " num)? : expectClause
syntax (name := expectAgree) &"agree" (ppSpace str)+ (&" under " str)? (&" stages " str)? : expectClause
syntax (name := expectOracle) &"oracle" (ppSpace str)+ (&" of " str)? (&" under " str)? ((" × " <|> " ≥ " <|> " ≤ ") num)? : expectClause
syntax (name := expectAllocs) &"allocs" (ppSpace allocTerm)+ ppSpace ("≤" <|> "≥" <|> &"within") num : expectClause
syntax (name := expectRefuse) &"refuse" ppSpace str ppSpace str (" at " str)? (&" other " str)? (&" says " str)? : expectClause

syntax (name := expectAttr) "expect " expectClause,+ : attr


def expectNodes (s : Syntax) : List Syntax :=
  s :: s.getArgs.toList ++ s.getArgs.toList.flatMap (·.getArgs.toList)

def expectStrs (s : Syntax) : List String := (expectNodes s).filterMap (·.isStrLit?)

def expectNum (s : Syntax) : Option Nat := (expectNodes s).findSome? (·.isNatLit?)

def expectAtoms : Syntax → List String
  | .atom _ v => [v]
  | .node _ _ as => (as.map expectAtoms).toList.flatten
  | _ => []

def allocTermOf (t : Syntax) : AttrM AllocTerm := do
  let as := expectAtoms t
  let some args := (expectStrs t).head? | throwErrorAt t "allocs: an argument string"
  let metric := if as.contains "peak" then AllocMetric.peak ((expectNum t).getD 0) else if as.contains "frames" then .frames else .total
  return { neg := as.contains "-", lean := as.contains "lean", metric, args }
def expectLeaves (s : Syntax) : List Syntax :=
  if s.isStrLit?.isSome || s.isNatLit?.isSome || s.getArgs.isEmpty then [s] else
  match s with
  | .node _ _ as => (as.map expectLeaves).toList.flatten
  | _ => [s]

def expectMatch (src : String) (c : Syntax) : AttrM ExpectClause := do
  let mut neg := false
  let mut last := false
  let mut res : List String := []
  let mut fn : Option String := none
  let mut under : Option String := none
  let mut cnt : Option Cnt := none
  let mut o : MOpts := {}
  let mut mode := ""
  let mut op := ""
  let mut bf := ""
  let mut bev := false
  for l in expectLeaves c do
    if let some s := l.isStrLit? then
      match mode with
      | "in" => fn := some s
      | "under" => under := some s
      | "from" => o := { o with «from» := some s }
      | "until" => o := { o with «until» := o.«until» ++ [s] }
      | "except" => o := { o with except := some s }
      | "of" => o := { o with «of» := some s }
      | "lib" => o := { o with lib := some s }
      | "bind1" => bf := s
      | "bind2" => o := { o with bind := some (bev, bf, s) }
      | _ => res := res ++ [s]
      if mode == "bind1" then mode := "bind2" else if mode != "until" then mode := ""
    else if let some n := l.isNatLit? then
      cnt := some (match op with | "≥" => .atLeast n | "≤" => .atMost n | _ => .exact n)
    else if l.isAtom then
      let a := l.getAtomVal.trimAscii.toString
      match a with
      | "noc" => neg := true
      | "last" => last := true
      | "sum" => o := { o with sum := true }
      | "in" => mode := "in"
      | "under" => mode := "under"
      | "from" => mode := "from"
      | "until" => mode := "until"
      | "except" => mode := "except"
      | "of" => mode := "of"
      | "lib" => mode := "lib"
      | "bind" => mode := "bind1"; bev := false
      | "every" => mode := "bind1"; bev := true
      | "fails" => o := { o with fails := true }
      | "json" => o := { o with json := true }
      | "×" | "≥" | "≤" => op := a
      | _ => pure ()
  if res.isEmpty then throwErrorAt c "a pattern"
  if neg && cnt.isSome then throwErrorAt c "noc takes no count"
  if src != "c" && fn.isSome then throwErrorAt c "in belongs to c"
  if o.lib.isSome && src != "c" && src != "hout" && src != "herr" then throwErrorAt c "lib belongs to c, hout and herr"
  if o.«of».isSome && src != "c" && src != "hout" && src != "herr" then throwErrorAt c "of belongs to c, hout and herr"
  if (src == "out" || src == "err") && o != {} then throwErrorAt c "under, from, except and fails do not apply to the binary's output"
  return .cmatch neg src last res fn under cnt o

def expectClauseRest (c : Syntax) : AttrM ExpectClause := do
  let k := c.getKind
  if k == ``expectSrc then return .src ((expectStrs c[1]).headD "")
  if k == ``expectSh then return .sh ((expectStrs c[1]).headD "")
  if k == ``expectIgnore then return .ignore (expectStrs c[1])
  if k == ``expectVariant then
    return .variant (" ".intercalate (expectStrs c[1])) (expectStrs c[2]).head? (expectNum c[3])
  if k == ``expectCmd then return .cmd (expectStrs c[1]) ((expectNum c[2]).getD 0)
  if k == ``expectAgree then return .agree (expectStrs c[1]) (expectStrs c[2]).head? (expectStrs c[3]).head?
  if k == ``expectOracle then
    let ss := expectStrs c[1]
    let atoms := expectAtoms c[4]
    let cnt := (expectNum c[4]).map fun n => if atoms.contains "≥" then Cnt.atLeast n else if atoms.contains "≤" then Cnt.atMost n else Cnt.exact n
    return .oracle ss (expectStrs c[2]).head? (expectStrs c[3]).head? cnt
  if k == ``expectExec then
    return .exec { args := expectStrs c[1], stdin := (expectStrs c[2]).head?, env := expectStrs c[3], exit := (expectNum c[4]).getD 0, out := expectStrs c[5], err := expectStrs c[6], errOnly := expectStrs c[7], stack := expectNum c[8] }
  if k == ``expectCflags then return .cflags (expectStrs c[1] ++ (if (expectAtoms c[3]).any (·.trimAscii == "paranoid") then ["@paranoid"] else [])) (expectStrs c[2])
  if k == ``expectObj || k == ``expectNoobj then
    let some re := (expectStrs c[1]).head? | throwErrorAt c "obj: a pattern"
    return .objm (k == ``expectNoobj) re ((expectStrs c[2]).head?.getD "nm -u") (expectStrs c[3]).head?
  if k == ``expectSchema then return .schema
  if k == ``expectSites then return .sites (expectStrs c[1])
  if k == ``expectFail then return .fail (expectStrs c[1])
  if k == ``expectAllocs then
    let ts ← c[1].getArgs.toList.mapM allocTermOf
    let rel := (expectAtoms c[2]).headD "≤"
    return .allocs ts rel (c[3].isNatLit?.getD 0)
  if k == ``expectRefuse then
    let some id := (expectStrs c[1]).head? | throwErrorAt c "refuse: a diagnostic id"
    let some node := (expectStrs c[2]).head? | throwErrorAt c "refuse: a node"
    return .refuse id node (expectStrs c[3]).head? (expectStrs c[4]).head? (expectStrs c[5]).head?
  throwErrorAt c "unknown expect clause"

def expectClauseOf (c : Syntax) : AttrM ExpectClause := do
  let k := c.getKind
  if k == ``expectBudget then
    let key := c[0].getId.toString
    unless expectKeys.contains key do
      throwErrorAt c[0] s!"unknown expect key `{key}`: use one of {", ".intercalate expectKeys}"
    return .budget (key.replace "_" "-") (c[1].isNatLit?.getD 0)
  if k == ``expectDecl then return .decl
  if k == ``expectEmitted then return .emitted
  if k == ``expectRun then return .run
  if k == ``expectFlags then return .flags (expectStrs c[1])
  if k == ``expectExplain || k == ``expectRecord then
    return .explain (k == ``expectExplain) (expectStrs c[1]) (expectNum c[2])
  if k == ``expectC || k == ``expectNoc then return ← expectMatch "c" c
  if k == ``expectOut then return ← expectMatch "out" c
  if k == ``expectErr then return ← expectMatch "err" c
  if k == ``expectHout then return ← expectMatch "hout" c
  if k == ``expectHerr then return ← expectMatch "herr" c
  if k == ``expectProf then return ← expectMatch "prof" c
  if k == ``expectTrace then return ← expectMatch "trace" c
  if k == ``expectMsg then return ← expectMatch "msg" c
  if k == ``expectMutant then return .mutant ((expectStrs c[1]).headD "") (expectStrs c[2]).head? ((expectStrs c[3]).headD "") (expectStrs c[4]).head?
  if k == ``expectSamec then return .samec ((expectStrs c[1]).headD "") ((expectStrs c[1]).getD 1 "") ((expectStrs c[2]).headD "")
  if k == ``expectWithout then return .without (expectStrs c[1]) (expectStrs c[2]).head?
  if k == ``expectMemcap then return .memcap (c[1].isNatLit?.getD 1)
  if k == ``expectWithin then return .within (c[1].isNatLit?.getD 0)
  if k == ``expectExceeds then return .exceeds ((expectStrs c[1]).headD "") (expectStrs c[2]).head? ((expectStrs c[4]).headD "")
  if k == ``expectCounts then return .counts ((expectStrs c[1]).headD "") (expectStrs c[2]).head? ((expectAtoms c[3]).any (·.trimAscii == "=")) ((expectStrs c[4]).headD "") (expectStrs c[5]).head?
  if k == ``expectSmaller then return .smaller (c[1].isNatLit?.getD 1) (c[2].isNatLit?.getD 1) (expectStrs c[3]).head?
  if k == ``expectTwin then return .twin (expectStrs c[1]) (expectStrs c[2]).head?
  if k == ``expectLeanlib then return .leanlib (expectStrs c[1])
  if k == ``expectHpli then return .hpli
  if k == ``expectLibflags then return .libflags (expectStrs c[1])
  if k == ``expectElab then return .child false []
  if k == ``expectScript then return .child true (expectStrs c[1])
  expectClauseRest c

meta initialize expectParam.registerAttr {
    name := `expectAttr, descr := "a cost budget for hpl (KEY N), and what tests/ expect of the function (hpl)"
    getParam := fun _ stx => stx[1].getSepArgs.toList.mapM expectClauseOf }
