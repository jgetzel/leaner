module

public import Hpl.Base.Diag
public import Lean.Exception

public section

set_option autoImplicit false

namespace Hpl

inductive Fail where
  | cannot (fn why : String)
  | annot (id : DiagId) (fn msg remove fix : String)
  | target (bad : List (String × String)) (tgt : String)
  deriving Inhabited, DecidableEq, Repr

def Fail.text : Fail → String
  | .cannot fn why => s!"leaner: cannot compile `{fn}`: {why}"
  | .annot id fn msg _ fix => s!"leaner: error[{id.text}] `{fn}`: {msg}; fix: {fix}"
  | .target bad tgt =>
    s!"{"\n".intercalate (bad.map fun (g, w) => s!"leaner: cannot compile `{g}` for {tgt}: {w} (Hpl/Front/TargetIR.lean check32)")}\nhpl: {bad.length} function(s) not compilable for a 32-bit target; nothing written"

def Fail.fnName : Fail → Lean.Name
  | .cannot fn _ | .annot _ fn .. => fn.toName
  | .target .. => .anonymous

def Fail.mapStr (g : String → String) : Fail → Fail
  | .cannot fn why => .cannot (g fn) (g why)
  | .annot id fn msg rm fix => .annot id (g fn) (g msg) (g rm) (g fix)
  | .target bad tgt => .target (bad.map fun (a, b) => (g a, g b)) (g tgt)

def Fail.culprit? : Fail → Option (String × String)
  | .cannot fn why => some (fn, why)
  | .target ((g, w) :: _) _ => some (g, w)
  | .target [] _ | .annot .. => none

def Fail.retryLine (f : Fail) : Option String := f.culprit?.map fun (fn, why) => s!"retry\t{fn}\t{why}"

def Fail.fields : Fail → List String
  | .cannot fn why => ["cannot", fn, why]
  | .annot id fn msg rm fix => ["annot", id.text, fn, msg, rm, fix]
  | .target bad tgt => "target" :: tgt :: bad.flatMap fun (g, w) => [g, w]

private def pairs : List String → Option (List (String × String))
  | [] => some []
  | g :: w :: r => ((g, w) :: ·) <$> pairs r
  | [_] => none

def Fail.ofFields? : List String → Option Fail
  | ["cannot", fn, why] => some (.cannot fn why)
  | ["annot", id, fn, msg, rm, fix] => (DiagId.ofText? id).map (.annot · fn msg rm fix)
  | "target" :: tgt :: rest => (pairs rest).map (.target · tgt)
  | _ => none

def Fail.tag (f : Fail) : Lean.Name := (f.fields).foldl .str (.str .anonymous "_hplFail")

private def strs : Lean.Name → List String → Option (List String)
  | .anonymous, acc => some acc
  | .str p s, acc => strs p (s :: acc)
  | .num .., _ => none

def Fail.ofTag? (n : Lean.Name) : Option Fail := do
  let "_hplFail" :: fs ← strs n [] | none
  Fail.ofFields? fs

def Fail.message (f : Fail) : Lean.MessageData := .tagged f.tag (.ofFormat (.text f.text))

def Fail.ofMessage? : Lean.MessageData → Option Fail
  | .withContext _ m | .withNamingContext _ m => Fail.ofMessage? m
  | .tagged t _ => Fail.ofTag? t
  | _ => none

def Fail.throw {α : Type} {m : Type → Type} [Monad m] [Lean.MonadError m] (f : Fail) : m α :=
  Lean.throwError f.message

def Fail.of? : Lean.Exception → Option Fail
  | .error _ m => Fail.ofMessage? m
  | .internal .. => none

def Fail.ofText? (s : String) : Option Fail := do
  let rest ← s.dropPrefix? "leaner: cannot compile `"
  let fn := (rest.takeWhile (· != '`')).toString
  let why ← ((rest.dropWhile (· != '`')).toString.dropPrefix? "`: ").map (·.toString)
  let f := Fail.cannot fn why
  if f.text == s then some f else none

end Hpl
