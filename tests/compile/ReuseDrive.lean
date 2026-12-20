import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def isVarName (s : String) : Bool := s.startsWith "x_" && s.length > 2 && (s.drop 2).toString.all Char.isDigit

def ctorCall (s pre : String) : Option (String × String) := do
  let r ← (s.dropPrefix? pre).map (·.toString)
  let sfx := r.toList.takeWhile fun c => c.isLower || c.isDigit || c == '_'
  let r2 := String.ofList (r.toList.drop sfx.length)
  let r3 ← (r2.dropPrefix? "(").map (·.toString)
  pure (String.ofList sfx, r3)

def selfst (ls : List String) : Nat := Id.run do
  let mut get : List (String × String) := []
  let mut tok : List (String × String) := []
  let mut cell : List (String × String) := []
  let mut res := false
  let mut n := 0
  for l in ls do
    let eq := l.splitOn " = "
    let asVars : Option (String × String) :=
      match eq with
      | [a, b] => if isVarName a && b.endsWith ";" && isVarName (b.dropEnd 1).toString then some (a, (b.dropEnd 1).toString) else none
      | _ => none
    let aliasRest : Option (String × String) :=
      match eq with
      | a :: rest@(_ :: _) =>
        let b := " = ".intercalate rest
        match b.splitOn ";" with
        | v :: tl => if isVarName a && isVarName v && (let t := ";".intercalate tl; t == "" || t.startsWith " lean_ctor_set_tag(") then some (a, v) else none
        | _ => none
      | _ => none
    let getL : Option (String × String) :=
      match eq with
      | v :: rest@(_ :: _) =>
        if !isVarName v then none else
        match ctorCall (" = ".intercalate rest) "lean_ctor_get" with
        | some (sfx, r) =>
          if r.endsWith ");" then
            match (r.dropEnd 2).toString.splitOn ", " with
            | c :: off@(_ :: _) => if isVarName c then some (v, s!"{sfx}|{c}|{", ".intercalate off}") else none
            | _ => none
          else none
        | none => none
      | _ => none
    if let some (v, k) := getL then
      get := (v, k) :: get
      continue
    if (l.splitOn "lean_is_exclusive(x_").tail.any fun p =>
        let ds := p.toList.takeWhile Char.isDigit
        !ds.isEmpty && String.ofList (p.toList.drop ds.length) == ")))" ++ " {" then
      res := true
      continue
    if res then
      if let some (a, b) := asVars then
        tok := (a, b) :: tok
        res := false
        continue
    if let some (a, b) := aliasRest then
      if let some t := tok.lookup b then cell := (a, t) :: cell
      continue
    if let some (sfx, r) := ctorCall l "lean_ctor_set" then
      if r.endsWith ");" then
        let parts := (r.dropEnd 2).toString.splitOn ", "
        if parts.length ≥ 3 then
          let x := parts.head!
          let y := parts.getLast!
          let off := ", ".intercalate (parts.drop 1).dropLast
          if isVarName x && isVarName y then
            if let some c := cell.lookup x then
              if get.lookup y == some s!"{sfx}|{c}|{off}" then n := n + 1
  return n

def bodyOf (c name : String) : List String :=
  let rec go : List String → Bool → Array String → Array String
    | [], _, acc => acc
    | l :: r, on, acc =>
      if l.startsWith "/* hpl: " then go r (l == s!"/* hpl: {name} */") (if l == s!"/* hpl: {name} */" then acc.push l else acc)
      else go r on (if on then acc.push l else acc)
  (go (c.splitOn "\n") false #[]).toList

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let src ← stageSrc d "tests/compile/Reuse.lean"
  let roots := (declsOf (← IO.FS.readFile "tests/compile/Reuse.lean")).foldl (fun a n => a ++ #["--decl", n]) #[]
  let hc := (d / "hpl.c").toString
  discard <| runOk "hpl Reuse" hplExe (#[src, "-o", hc] ++ roots)
  let c ← IO.FS.readFile hc
  let b := bodyOf c "RB.ins._hpl_fast"
  if b.isEmpty then fail "RB.ins._hpl_fast not found"
  unless selfst b == 0 do fail "RB.ins stores a field of the reset cell into the same slot again"
  let nk := (d / "nokeep.c").toString
  let (rc, _, _) ← R.parts <$> exec hplExe #[src, "-o", nk, "--decl", "RB.ins", "-Z", "disable=keep-fields"]
  unless rc == 0 do fail "leaner --decl RB.ins -Z disable=keep-fields fails"
  let b2 := bodyOf (← IO.FS.readFile nk) "RB.ins._hpl_fast"
  unless selfst b2 > 0 do fail "the check finds no self-store under -Z disable=keep-fields (the check is blind)"
  return s!"RB.ins stores no field of the reset cell into the same slot; the same check finds {selfst b2} self-store(s) under -Z disable=keep-fields"

@[expect script "{dir}", msg "^ok: Reuse: "]
def main (args : List String) : IO UInt32 := finish "Reuse" (check args.head!)
