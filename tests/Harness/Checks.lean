import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive

open System Harness.Base Harness.Strip
open Harness.Drive (leanc)

namespace Harness.Checks

def declsOf (src : String) : List String :=
  (lns src).filterMap fun l => do
    guard (l.startsWith "@[")
    let (attr, rest) ← match (dropS 2 l).splitOn "]" with
      | a :: r => some (a, "]".intercalate r)
      | [] => none
    guard ((attr.splitOn ",").any fun it => let t := it.trimAscii.toString; t == "decl" || t == "expect decl")
    let n ← ((rest.splitOn " ").filter (· != "") |>.dropWhile (· != "def"))[1]?
    return String.ofList (n.toList.takeWhile fun c => c != '(' && c != ':')

def seqIn (s : String) : List String → Bool
  | [] => true
  | p :: ps => match s.splitOn p with
    | _ :: _ :: _ => seqIn ((s.splitOn p).tail!.foldl (fun a b => if a.isEmpty then b else a ++ p ++ b) "") ps
    | _ => false

def records (p : FilePath) : IO (Array Lean.Json) := do
  let ls := ((← IO.FS.readFile p).splitOn "\n").filter (!·.isEmpty)
  ls.toArray.mapM fun l => IO.ofExcept (Lean.Json.parse l)

def symOf (rs : Array Lean.Json) (fn kind : String) (needShapes : Bool := false) : IO String := do
  for r in rs do
    let f := (r.getObjValAs? String "fn").toOption
    let k := (r.getObjValAs? String "kind").toOption
    let sh := (r.getObjVal? "shapes").toOption.isSome
    if f == some fn && k == some kind && (!needShapes || sh || kind == "worker") then
      if let some s := (r.getObjValAs? String "sym").toOption then return s
  fail s!"no {kind} record of {fn}"

def bytes (p : FilePath) : IO Nat := return (← IO.FS.readFile p).utf8ByteSize

def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

partial def delMatching (ls : List String) (m : String) (extra : Nat) : List String :=
  match ls with
  | [] => []
  | l :: r => if l == m then delMatching (r.drop extra) m extra else l :: delMatching r m extra

def runArgs (p : FilePath) (args : Array String) : IO (UInt32 × String) := R.merged <$> exec p.toString args #[("LEAN_BACKTRACE", some "0")]

def linkObjs (what : String) (w : FilePath) (objs : List String) (out : String) : IO Unit :=
  let paths : Array String := objs.toArray.map fun (o : String) => (w / o).toString
  leanc what (paths ++ #["-o", (w / out).toString])

def runSplit (p : FilePath) (args : Array String) : IO (UInt32 × String × String) := do
  let r ← IO.Process.output { cmd := "timeout", args := #["120", p.toString] ++ args, env := #[("LEAN_BACKTRACE", some "0")], stdin := .null }
  return (r.exitCode, r.stdout, r.stderr)

def leadNat (s : String) : Nat := (String.ofList (s.toList.takeWhile Char.isDigit)).toNat?.getD 0

def afterKey (l key : String) : Option String :=
  match l.splitOn key with
  | _ :: rest :: _ => some rest
  | _ => none

def stageSrc (d : FilePath) (f : String) : IO String := do
  let o := d / (f.splitOn "/").getLast!
  IO.FS.writeFile o (stripExpect (← IO.FS.readFile f))
  return o.toString

def leanLib : IO String := do
  let (_, o, _) ← R.parts <$> exec "lean" #["--print-prefix"]
  return o.trimAscii.toString ++ "/lib/lean"

def liveO (d : FilePath) : IO String := do
  let o := (d / "live.o").toString
  leanc "live.o" #["-c", "tests/Harness/live.c", "-o", o]
  return o

def linkRun (d : FilePath) (what : String) (objs : Array String) (out : String) : IO Unit :=
  leanc what (objs ++ #["-o", (d / out).toString])

def replaceFirstPerLine (c pat rep : String) : String :=
  "\n".intercalate ((c.splitOn "\n").map fun l =>
    match l.splitOn pat with
    | a :: b :: rest => a ++ rep ++ pat.intercalate (b :: rest)
    | _ => l)

def expectObjs : Array String := #["Expect", "ExpectClause", "Ext"].map (s!".lake/build/ir/Leaner/Annot/{·}.c.o.export")

inductive Tk where
  | lit (s : String)
  | dig
  | pos
  | nsp
  | any
  | opt (s : String)

partial def tkM : List Tk → List Char → Bool
  | [], _ => true
  | .lit s :: ts, cs => s.toList.isPrefixOf cs && tkM ts (cs.drop s.length)
  | .opt s :: ts, cs => tkM (.lit s :: ts) cs || tkM ts cs
  | .dig :: ts, cs => (List.range ((cs.takeWhile Char.isDigit).length + 1)).any fun k => tkM ts (cs.drop k)
  | .pos :: ts, cs => match cs with
    | c :: r => c.isDigit && c != '0' && tkM (.dig :: ts) r
    | [] => false
  | .nsp :: ts, cs => (List.range ((cs.takeWhile (· != ' ')).length + 1)).any fun k => tkM ts (cs.drop k)
  | .any :: ts, cs => (List.range (cs.length + 1)).any fun k => tkM ts (cs.drop k)

def tkLine (ts : List Tk) (l : String) : Bool := tkM ts l.toList

def tkIn (ts : List Tk) (l : String) : Bool := tkM (.any :: ts) l.toList

def nonEmpty (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)

def chompNl (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == '\n')).reverse

def nlCount (s : String) : Nat := s.toList.countP (· == '\n')

def jstr (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

def jsonLines (what s : String) : IO (List Lean.Json) :=
  (nonEmpty s).mapM fun l => match Lean.Json.parse l with
    | .ok j => pure j
    | .error e => fail s!"{what}: not JSON ({e}): {l}"

def changed (what a b : String) : IO Unit := do
  if a == b then fail s!"{what}: the edit changes nothing"

end Harness.Checks
