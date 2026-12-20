open System

namespace Harness.Base

structure R where
  code : Nat
  out : String
  err : String
  deriving Inhabited

def R.both (r : R) : String := r.out ++ "\n" ++ r.err

def R.merged (r : R) : UInt32 × String := (r.code.toUInt32, r.out ++ r.err)

def R.parts (r : R) : UInt32 × String × String := (r.code.toUInt32, r.out, r.err)

def fail {α} (msg : String) : IO α := throw (IO.userError msg)

def must (b : Bool) (msg : String) : IO Unit := unless b do fail msg

def has (hay needle : String) : Bool := (hay.splitOn needle).length > 1

def lns (s : String) : List String := s.splitOn "\n"

def hasLine (s : String) (p : String → Bool) : Bool := (lns s).any p

def hasLn (s l : String) : Bool := (lns s).contains l

def joinFns (t : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Option String := none
  let mut depth : Int := 0
  for l in lns t do
    let opens : Int := (l.toList.filter (· == '{')).length
    let closes : Int := (l.toList.filter (· == '}')).length
    match cur with
    | some c =>
      depth := depth + opens - closes
      if depth ≤ 0 then
        out := out.push (c ++ " " ++ l)
        cur := none
      else cur := some (c ++ " " ++ l)
    | none =>
      if l.endsWith "{" && opens > closes then
        cur := some l
        depth := opens - closes
      else out := out.push l
  return "\n".intercalate (out.toList ++ cur.toList)

partial def globL : List Char → List Char → Bool
  | [], s => s.isEmpty
  | '*' :: p, s => globL p s || (match s with | [] => false | _ :: t => globL ('*' :: p) t)
  | _ :: _, [] => false
  | c :: p, d :: s => c == d && globL p s

def glob (p s : String) : Bool := globL p.toList s.toList

def mapLines (s : String) (f : String → String) : String := "\n".intercalate ((s.splitOn "\n").map f)

def tabs (l : String) : List String := l.splitOn "\t"

def wordCh (c : Char) : Bool := c.isAlphanum || c == '_'

def dropS (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)

def directives (text : String) : List (String × String) :=
  (lns text).filterMap fun l =>
    if !l.startsWith "-- " then none
    else match (dropS 3 l).splitOn ": " with
      | k :: v :: vs => if !k.isEmpty && k.all Char.isLower then some (k, ": ".intercalate (v :: vs)) else none
      | _ => none

def rstrip (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == ' ')).reverse

def cSpecWords : List String := ["LEAN_EXPORT", "static", "inline", "extern"]

def cAttrEnd : Nat → List Char → List Char
  | _, [] => []
  | d, '(' :: r => cAttrEnd (d + 1) r
  | d, ')' :: r => if d ≤ 1 then r else cAttrEnd (d - 1) r
  | d, _ :: r => cAttrEnd d r

def cSpecs : Nat → List Char → List String × List Char
  | 0, cs => ([], cs)
  | n + 1, cs =>
    let cs := cs.dropWhile (· == ' ')
    let s := String.ofList cs
    if s.startsWith "__attribute__((" then
      let (ws, r) := cSpecs n (cAttrEnd 0 (cs.drop 13))
      ("__attribute__" :: ws, r)
    else match cSpecWords.find? fun w => s.startsWith (w ++ " ") with
      | some w => let (ws, r) := cSpecs n (cs.drop (w.length + 1)); (w :: ws, r)
      | none => ([], cs)

def cHead (l : String) : List String × String :=
  let (ws, r) := cSpecs l.length l.toList
  (ws, String.ofList r)

def tailOf (s : String) (n : Nat := 20) : String :=
  let ls := (lns s).filter (!·.isEmpty)
  "\n".intercalate (ls.drop (ls.length - n))

def hplMarkers (c : String) : List String := (lns c).filter (·.startsWith "/* hpl: ")

def outDir : FilePath := ".lake" / "test-lean"

def optionsFile : FilePath := outDir / "options"

def suiteOption (k : String) : IO (Option String) := do
  match ← (IO.FS.readFile optionsFile).toBaseIO with
  | .ok t => return (lns t).findSome? fun l => if l.startsWith (k ++ "=") then some (dropS (k.length + 1) l) else none
  | .error _ => return none

def emitOnly : IO Bool := return (← suiteOption "emit").isSome

def natOption (k : String) (dflt : Nat) : IO Nat := return ((← suiteOption k).bind String.toNat?).getD dflt

def jobsFlag : IO (Array String) := return ((← suiteOption "jobs").map fun n => #["-j", n]).getD #[]

def stepLimit : IO Nat := natOption "step-timeout" 900

def runLimit : IO Nat := natOption "run-timeout" 120

def fileLimit : IO Nat := natOption "file-timeout" 1800

def oracleKeys : List String := ["check-log", "oracle-cache", "check-commit"]

def oracleFlags : IO (Array String) := do
  let mut out := #[]
  for k in oracleKeys do
    if let some v ← suiteOption k then out := out ++ #["-T", s!"{k}={v}"]
  return out

def oracleMainArgs (flags : Array String) (args : List String := []) : Array String :=
  #["-T", "oracle", "--only", "main", "-T", "steps=2000000000"] ++ flags ++ #["-T", "oracle-main"] ++ args.toArray

def oracleField (key line : String) : String :=
  let pre := key ++ "="
  ((tabs line).find? (·.startsWith pre) |>.map (dropS pre.length)).getD ""

def oracleStages (summary : String) : List String :=
  ((oracleField "stages" summary).splitOn ",").filter (!·.isEmpty)

def withOracle (args : Array String) : IO (Array String) := do
  let some i := (List.range args.size).find? fun i => args[i]! == "-T" && args[i + 1]? == some "oracle" | return args
  return args.extract 0 (i + 2) ++ (← oracleFlags) ++ args.extract (i + 2) args.size

def exec (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) (limit : Option Nat := none) : IO R := do
  let lim ← match limit with
    | some l => pure l
    | none => stepLimit
  let r ← IO.Process.output { cmd := "timeout", args := #[toString lim, cmd] ++ args, env, stdin := .null, cwd }
  return { code := r.exitCode.toNat, out := r.stdout, err := r.stderr }

def ok (r : R) (what : String) : IO R := do
  must (r.code == 0) s!"{what} exited {r.code}\n{r.out}{r.err}"
  return r

def okTail (r : R) (what : String) : IO R := do
  must (r.code == 0) s!"{what} exited {r.code}\n{tailOf r.both}"
  return r

def runOk (what cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) : IO String := do
  let r ← exec cmd args env cwd
  unless r.code == 0 do fail s!"{what}: {cmd} exits {r.code}\n{tailOf (r.out ++ r.err)}"
  return r.out ++ r.err

def rmrf (f : FilePath) : IO Unit := do
  if ← f.pathExists then
    if ← f.isDir then IO.FS.removeDirAll f else IO.FS.removeFile f

end Harness.Base
