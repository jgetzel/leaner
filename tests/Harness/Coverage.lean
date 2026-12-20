import Harness.Base

open System Harness.Base

namespace Harness.Coverage

structure Entry where
  pat : String
  why : String

def unrunFile : FilePath := "tests" / "unrun.tsv"

def parse (txt : String) : Except String (List Entry) :=
  (lns txt).filter (!·.isEmpty) |>.mapM fun l =>
    match tabs l with
    | [p, w] => if p.isEmpty || w.isEmpty then .error s!"{unrunFile}: empty field in '{l}'" else .ok { pat := p, why := w }
    | _ => .error s!"{unrunFile}: '{l}' is not PATTERN, TAB, REASON"

def isTestSource (f : FilePath) : Bool :=
  f.extension == some "lean" && !["Harness", "Harness.lean"].contains (f.components.getD 1 "") && !f.components.any (·.startsWith ".")

def Entry.exact (e : Entry) : Bool := !e.pat.contains '*'

def entryOf (es : List Entry) (f : String) : Option Entry := es.find? (glob ·.pat f)

def problems (files : List String) (runs : String → Bool) (es : List Entry) : List String :=
  let loose := files.filter fun f => !runs f && !es.any (glob ·.pat f)
  let stale := es.filter fun e => !files.any (glob e.pat)
  loose.map (s!"{·}: not run (no @[expect] clause) and not listed in {unrunFile}")
    ++ stale.map (s!"{unrunFile}: '{·.pat}' matches no test file")

end Harness.Coverage
