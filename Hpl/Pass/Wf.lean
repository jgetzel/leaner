module

public import Hpl.Front.Fresh
public import Hpl.Pass.Imply
public import Hpl.Pass.Facts
public import Hpl.Front.IRUtil
open Gear

public section

namespace Hpl.Wf

def insAll : List Var → Std.HashSet Var → Std.HashSet Var
  | [], s => s
  | x :: xs, s => insAll xs (s.insert x)

def inScope (vs : Std.HashSet Var) (js : List (JoinId × Nat)) (c : Code) : Bool :=
  Code.walk (fun (vs, js) _ fc => match fc with
    | .let x _ _ e k => (Expr.vars e).all vs.contains && k (vs.insert x, js)
    | .jp j ps _ b k => b (insAll (ps.map (·.1)) vs, (j, ps.length) :: js) && k (vs, (j, ps.length) :: js)
    | .jmp j xs => xs.all (vs.contains ·.var) && js.lookup j == some xs.length
    | .cases x alts d => vs.contains x.var && alts.all (·.2 (vs, js)) && (match d with | some c => c (vs, js) | none => true)
    | .ret x => vs.contains x.var
    | .unreachable => true
    | .inc x _ k | .dec x k => vs.contains x && k (vs, js)) (vs, js) c

section
set_option linter.unusedSimpArgs false
variable {vs : Std.HashSet Var} {js : List (JoinId × Nat)}

attribute [irreducible] inScope

end

def jd (J : List JoinId) (c : Code) : Bool :=
  Code.walk (fun J _ fc => match fc with
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k J
    | .jp j _ _ b k => !J.contains j && b (j :: J) && k (j :: J)
    | .cases _ alts d => alts.all (·.2 J) && (match d with | some c => c J | none => true)
    | .jmp .. | .ret _ | .unreachable => true) J c

section
set_option linter.unusedSimpArgs false
variable {J : List JoinId}

attribute [irreducible] jd

end

def callsOk (m : Std.HashMap Lean.Name Decl) (c : Code) : Bool :=
  (Check.lets c).all fun (_, _, e) => match e with
    | .call f xs => match m[f]? with
      | some d => d.formals.length == xs.length
      | none => false
    | _ => true

private def hasBounds (d : Decl) : Bool := d.formals.any (·.bound.isSome)

def declWhy (m : Std.HashMap Lean.Name Decl) (b : Bool) (d : Decl) : Option String :=
  if b && hasBounds d then some "has Decl.bounds entries before Narrow"
  else if !inScope (insAll (d.formals.map (·.x)) {}) [] d.body then
    some "reads a variable outside its scope, or jumps to a join point outside its scope or with another number of arguments"
  else if !Imply.fresh ((Decl.binders d).map (·.1)) {} then some "binds a variable twice"
  else if !jd [] d.body then some "declares a join point inside one of the same id"
  else if !callsOk m d.body then some "calls a function the program does not define, or with another number of arguments"
  else none

def binderNames (b : Bool) (p : Program) : Option String :=
  match Fresh.paramClash p with
  | some why => some why
  | none => if b then (p.decls.find? hasBounds).map fun d => s!"`{d.name}` has Decl.bounds entries before Narrow" else none

def names (b : Bool) (p : Program) : Option String :=
  match p.checked with
  | .error why => some why
  | .ok p => binderNames b p

def check (b : Bool) (p : Program) : Except String Unit := do
  let p ← p.checked
  match Fresh.paramClash p with
  | some why => throw why
  | none =>
    let m := p.declMap
    match p.decls.findSome? fun d => (declWhy m b d).map (d, ·) with
    | some (d, why) =>
      let c : Check.Ctx := { decls := m, exts := p.extMap, typed := false, ret := d.ret.lay }
      let detail := match (Check.decl c none d).toList with | e :: _ => s!" ({e})" | [] => ""
      throw s!"`{d.name}` {why}{detail}"
    | none => pure ()

def metaWhy (d : Decl) : Option String :=
  let b := Check.bound d
  ((Check.tabs d).find? (fun e => !b.contains e.2)).map fun (t, x) => s!"Decl.{t} of `{d.name}` names x_{x}, which is not bound"

def staleRecord : String := "wf-stale"

def stale (pass : String) (p : Program) : Array String :=
  p.decls.foldl (init := #[]) fun acc d =>
    let b := Check.bound d
    let bad := (Check.tabs d).filter fun e => !b.contains e.2
    let first := bad.foldl (fun (r : List (String × Var)) e => if r.any (·.1 == e.1) then r else r ++ [e]) []
    first.foldl (fun acc (t, x) => acc.push s!"wf-stale\t{pass}\t{d.name}\t{t}\tx_{x}\tbound") acc

def tables (p : Program) : Option String := (p.decls.findSome? metaWhy) <|> p.objectError?

end Hpl.Wf
