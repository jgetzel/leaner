import Harness.Base

open Harness.Base

namespace Harness.Strip

def stripAttrs (s : String) : String :=
  let cs := s.toList.toArray
  let n := cs.size
  let isId (c : Char) := c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'
  let rec skipStr (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      if i ≥ n then i
      else if cs[i]! == '\\' then skipStr (i + 2) fuel
      else if cs[i]! == '"' then i + 1
      else skipStr (i + 1) fuel
  let rec skipBlock (i depth : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      if i + 1 ≥ n then n
      else if cs[i]! == '/' && cs[i + 1]! == '-' then skipBlock (i + 2) (depth + 1) fuel
      else if cs[i]! == '-' && cs[i + 1]! == '/' then (if depth ≤ 1 then i + 2 else skipBlock (i + 2) (depth - 1) fuel)
      else skipBlock (i + 1) depth fuel
  let rec skipLine (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 => if i ≥ n || cs[i]! == '\n' then i else skipLine (i + 1) fuel
  let rec closeAttr (i : Nat) (depth : Nat) (commas : List Nat) (fuel : Nat) : Nat × List Nat :=
    match fuel with
    | 0 => (n, commas)
    | fuel + 1 =>
      if i ≥ n then (n, commas)
      else
        let c := cs[i]!
        if c == '"' then closeAttr (skipStr (i + 1) n) depth commas fuel
        else if c == '\'' && i + 2 < n && cs[i + 2]! == '\'' && (i == 0 || !isId cs[i - 1]!) then closeAttr (i + 3) depth commas fuel
        else if c == '[' || c == '(' || c == '{' then closeAttr (i + 1) (depth + 1) commas fuel
        else if c == ']' || c == ')' || c == '}' then (if depth == 0 then (i, commas.reverse) else closeAttr (i + 1) (depth - 1) commas fuel)
        else if c == ',' && depth == 0 then closeAttr (i + 1) depth (i :: commas) fuel
        else closeAttr (i + 1) depth commas fuel
  let rec skipEsc (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 => if i ≥ n then n else if cs[i]! == '\'' then i + 1 else skipEsc (i + 1) fuel
  let slice (a b : Nat) : String := String.ofList ((cs.extract a b).toList)
  let isExpect (a : Nat) : Bool :=
    let t := (slice a (min n (a + 12))).trimAsciiStart.toString
    t.startsWith "expect" && ((dropS 6 t).startsWith " " || (dropS 6 t).startsWith "\n")
  let rec go (i : Nat) (out : String) (fuel : Nat) : String :=
    match fuel with
    | 0 => out
    | fuel + 1 =>
      if i ≥ n then out
      else
        let c := cs[i]!
        if c == '"' then
          let j := skipStr (i + 1) n
          go j (out ++ slice i j) fuel
        else if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
          let j := skipLine i n
          go j (out ++ slice i j) fuel
        else if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
          let j := skipBlock (i + 2) 1 n
          go j (out ++ slice i j) fuel
        else if c == '\'' && i + 3 < n && cs[i + 1]! == '\\' && (i == 0 || !isId cs[i - 1]!) then
          let j := skipEsc (i + 3) n
          go j (out ++ slice i j) fuel
        else if c == '\'' && i + 2 < n && cs[i + 2]! == '\'' && (i == 0 || !isId cs[i - 1]!) then
          go (i + 3) (out ++ slice i (i + 3)) fuel
        else if c == '@' && i + 1 < n && cs[i + 1]! == '[' then
          let (e, commas) := closeAttr (i + 2) 0 [] n
          let starts := (i + 2) :: commas.map (· + 1)
          match starts.find? isExpect with
          | none => go (e + 1) (out ++ slice i (e + 1)) fuel
          | some st =>
            let keepEnd := if st == i + 2 then i + 2 else st - 1
            let nl := String.ofList (((cs.extract st e).toList).filter (· == '\n'))
            if st == i + 2 then go (e + 1) (out ++ "/-- -/" ++ nl) fuel
            else go (e + 1) (out ++ slice i keepEnd ++ "]" ++ nl) fuel
        else go (i + 1) (out.push c) fuel
  go 0 "" (n + 1)

def stripExpect (s : String) : String :=
  let t := stripAttrs s
  "\n".intercalate ((t.splitOn "\n").map fun l => if l.trimAscii.toString == "import Leaner.Annot.Expect" then "" else l)

end Harness.Strip
