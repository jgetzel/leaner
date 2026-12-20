module

import Hpl.Front.Again
public import Hpl.Pass.Wf
public import Hpl.Pass.PassM
public import Hpl.Pass.VersionBase
public import Hpl.Front.IRUtil
import Hpl.Pass.LayoutEnv

public section

namespace Hpl.Sink

open Std (HashMap HashSet)

abbrev M := StateM Nat

def sinkable (consts : List Lean.Name) (ty : Place.TL) : Expr → Bool
  | .mk _ | .ctor .. | .pap .. => true
  | .conv c _ => c.kind ty.key == .natBox
  | .prim f [] => consts.contains f
  | .prim .. | .lit .. | .var .. | .call .. | .proj .. | .ap .. | .arith .. | .natCmp .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false

def blocks (x : Var) (stop : List Var) (e2 : Expr) (k : Code) : Bool :=
  (Expr.vars e2).contains x || (e2 matches .call .. && k matches .ret _) || (Expr.vars e2).any stop.contains

inductive JpMode where
  | stop
  | past
  | enter
  deriving DecidableEq, Repr, Inhabited

def once (cp : Var → Bool) (J : List JoinId) (c : Code) : Bool :=
  Code.walkP (fun J _ fc => match fc with
    | .let y _ _ _ (k, fk) => (!cp y || J.all (fun j => (Version.jumps j k).isEmpty)) && fk J
    | .jp j _ _ (b, fb) (_, fk) => fb (j :: J) && fk (if J.any (fun i => !(Version.jumps i b).isEmpty) then j :: J else J)
    | .cases _ alts d => alts.all (·.2.2 J) && d.all (·.2 J)
    | .inc _ _ (_, fk) | .dec _ (_, fk) => fk J
    | .jmp .. | .ret _ | .unreachable => true) J c

section
set_option linter.unusedSimpArgs false
variable {cp : Var → Bool} {J : List JoinId}

attribute [irreducible] once

end

def push (jm : JpMode) (gate : Var → Code → Bool) (stop : List Var) (keep : Bool) (x : Var) (ty : Place.TL) (ct : Bool) (e : Expr) (c : Code) : M Code :=
  Code.rewriteAgain Code.Measure.size (fun (gate, keep, x) c rec => match c, rec with
  | .let y t ct2 e2 k, rec => if blocks x stop e2 k then
        pure (.let x ty ct e (.let y t ct2 e2 k))
      else return .let y t ct2 e2 (← rec (gate, keep, x) ⟨k, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩)
  | .jp j ps jc b k, rec =>
      if !Version.mentions x b then
        if jm = .stop then pure (.let x ty ct e (.jp j ps jc b k))
        else return .jp j ps jc b (← rec (gate, keep, x) ⟨k, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩)
      else if jm ≠ .enter || !(Version.jumps j b).isEmpty then pure (.let x ty ct e (.jp j ps jc b k))
      else if !Version.mentions x k then
        return .jp j ps jc (← (if gate x b then rec (gate, keep, x) ⟨b, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩ else pure (.let x ty ct e b))) k
      else do
        let n0 ← get
        let x' ← fresh
        let b' ← (if gate x' (Code.mapVars (.uses fun y => if y = x then x' else y) b) then
            rec (gate, true, x') ⟨Code.mapVars (.uses fun y => if y = x then x' else y) b, .right _ (by rw [Code.nodeCount_mapVars, Code.nodeCount_jp]; omega)⟩
          else pure (.let x' ty ct e (Code.mapVars (.uses fun y => if y = x then x' else y) b)))
        let k' ← rec (fun y c => gate y c || !(Version.jumps j c).isEmpty, keep, x) ⟨k, Code.Measure.size.child (by simp [Code.out, Code.F.children])⟩
        return if once (fun y => y == x || n0 ≤ y) [j] k' then .jp j ps jc b' k' else .let x ty ct e (.jp j ps jc b k)
  | .cases s alts d, rec => do
    if s.var == x then return .let x ty ct e (.cases s alts d)
    let mut used := false
    let mut alts' := []
    for h : p in alts do
      let a := p.2
      let a' ← if !(Version.mentions x a) then pure a
        else if !used then (if gate x a then rec (gate, keep, x) ⟨a, Code.Measure.size.child (by
            simp only [Code.out, Code.F.children, List.mem_append, List.mem_map]; exact .inl ⟨p, h, rfl⟩)⟩ else pure (.let x ty ct e a))
        else do
          let x' ← fresh
          (if gate x' (Code.mapVars (.uses fun y => if y = x then x' else y) a) then
            rec (gate, true, x') ⟨Code.mapVars (.uses fun y => if y = x then x' else y) a, .right _ (by rw [Code.nodeCount_mapVars]; exact Code.nodeCount_lt_alt h)⟩
          else pure (.let x' ty ct e (Code.mapVars (.uses fun y => if y = x then x' else y) a)))
      used := used || Version.mentions x a; alts' := alts' ++ [(p.1, a')]
    let d' ← match hd : d with
      | some a => do
        if !(Version.mentions x a) then pure (some a)
        else if !used then pure (some (← (if gate x a then rec (gate, keep, x) ⟨a, .right _ (Code.nodeCount_lt_dflt' hd)⟩ else pure (.let x ty ct e a))))
        else do
          let x' ← fresh
          pure (some (← (if gate x' (Code.mapVars (.uses fun y => if y = x then x' else y) a) then
            rec (gate, true, x') ⟨Code.mapVars (.uses fun y => if y = x then x' else y) a, .right _ (by rw [Code.nodeCount_mapVars]; exact Code.nodeCount_lt_dflt' hd)⟩
          else pure (.let x' ty ct e (Code.mapVars (.uses fun y => if y = x then x' else y) a)))))
      | none => pure none
    return if keep && !(used || (match d with | some a => Version.mentions x a | none => false)) then .let x ty ct e (.cases s alts d)
      else .cases s alts' d'
  | k@(.jmp ..), _ | k@(.ret ..), _ | k@.unreachable, _ | k@(.inc ..), _ | k@(.dec ..), _ => pure (.let x ty ct e k)) (gate, keep, x) c

def walk (step : Var → Place.TL → Bool → Expr → Code → M Code) (c : Code) : M Code :=
  Code.rewriteM (Code.Hooks.toRewrite (ρ := Unit) {
    «let» := fun _ x ty ct e _ k => do
      let k ← k
      step x ty ct e k
    jp := fun _ j ps jc b k => return .jp j ps jc (← b) (← k)
    cases := fun _ x alts d => do
      let mut alts' := []
      for p in alts do alts' := alts' ++ [(p.1, ← p.2)]
      let d' ← match d with | some a => some <$> a | none => pure none
      return .cases x alts' d'
    inc := fun _ x n k => return .inc x n (← k)
    dec := fun _ x k => return .dec x (← k) }) () c

section
variable {step : Var → Place.TL → Bool → Expr → Code → M Code}

attribute [irreducible] walk

end

def reaches (jm : JpMode) (single : Bool) (x : Var) (stop : List Var) (c : Code) : Bool :=
  Code.walkP (ρ := Unit) (fun _ _ fc => match fc with
    | .let _ _ _ e2 (k, fk) => !blocks x stop e2 k && fk ()
    | .jp j _ _ (b, _) (k, fk) => if !Version.mentions x b then jm ≠ .stop && fk ()
        else jm = .enter && (Version.jumps j b).isEmpty && (!Version.mentions x k || (!single && fk ()))
    | .cases s alts d => s.var != x &&
        if single then alts.countP (Version.mentions x ·.2.1) + (d.any (Version.mentions x ·.1)).toNat == 1
        else alts.any (!Version.mentions x ·.2.1) || d.any (!Version.mentions x ·.1)
    | .jmp .. | .ret _ | .unreachable | .inc .. | .dec .. => false) () c

def float (jm : JpMode) (reach : Var → List Var → Code → Bool) (gate : Var → Code → Bool) (mov : Place.TL → Expr → Option (List Var))
    (keep : Var → Bool) (x : Var) (ty : Place.TL) (ct : Bool) (e : Expr) (k : Code) : M Code :=
  match mov ty e with
  | some stop => if reach x stop k then push jm gate stop (keep x) x ty ct e k else pure (.let x ty ct e k)
  | none => pure (.let x ty ct e k)

def floatOne (jm : JpMode) (stop : List Var) (x : Var) (ty : Place.TL) (ct : Bool) (e : Expr) (k : Code) : M Code :=
  let gate := fun y => reaches jm true y stop
  if gate x k then push jm gate stop true x ty ct e k else pure (.let x ty ct e k)

def sinkMov (consts : List Lean.Name) (ty : Place.TL) (e : Expr) : Option (List Var) :=
  if sinkable consts ty e then some [] else none

def code (consts : List Lean.Name) (rd : HashSet Var) : Code → M Code :=
  walk (float .stop (fun _ _ _ => true) (fun _ _ => true) (sinkMov consts) rd.contains)

def decl (consts : List Lean.Name) (d : Decl) : Decl :=
  { d with body := (code consts (HashSet.ofList (Layout.readsC d.body)) d.body).run' (Decl.firstVar d) }

def program (p : Program) : Program :=
  let consts := (p.exts.filter (·.kind matches .const ..)).map (·.name)
  p.mapDecls (decl consts)

def emptyArr : Expr → Bool
  | .prim f _ => match Prim.op? f with
    | some (.arr .arr .mkEmpty) => true
    | _ => false
  | _ => false

abbrev U := StateM Nat

def own : U Var := modifyGet fun n => (n, n + 1)

def split (x : Var) (ty : Place.TL) (e : Expr) (c : Code) : U Code :=
  Code.rewriteM (ρ := Unit) { node := fun _ c fc => match fc with
    | .let y t ct e2 k => do
      let k ← k
      if !((Expr.vars e2).contains x && Version.mentions x k) then return .let y t ct e2 k
      let x' ← own
      return .let x' ty false e (.let y t ct (Version.renameExpr (({} : HashMap Var Var).insert x x') e2) k)
    | .jp j ps jc b k => return .jp j ps jc (← b) (← k)
    | .cases s alts d => do
      let alts' ← alts.mapM fun p => return (p.1, ← p.2)
      let d' ← match d with | some a => some <$> a | none => pure none
      return .cases s alts' d'
    | .inc y n k => return .inc y n (← k)
    | .dec y k => return .dec y (← k)
    | .jmp .. | .ret _ | .unreachable => pure c } () c

section
variable {x : Var} {ty : Place.TL} {e : Expr}

attribute [irreducible] split

end

def unshareCode (c : Code) : U Code :=
  Code.rewriteM (ρ := Unit) { node := fun _ c fc => match fc with
    | .let x ty ct e k => do
      let k ← k
      return .let x ty ct e (← if emptyArr e then split x ty e k else pure k)
    | .jp j ps jc b k => return .jp j ps jc (← b) (← k)
    | .cases s alts d => do
      let alts' ← alts.mapM fun p => return (p.1, ← p.2)
      let d' ← match d with | some a => some <$> a | none => pure none
      return .cases s alts' d'
    | .inc y n k => return .inc y n (← k)
    | .dec y k => return .dec y (← k)
    | .jmp .. | .ret _ | .unreachable => pure c } () c

section

attribute [irreducible] unshareCode

end

def unshare (p : Program) : Program :=
  (p.mapDecls fun d =>
      { d with body := ((unshareCode d.body).run (Decl.firstVar d)).1 })

end Hpl.Sink

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure UnshareP where
  wfStrict : Bool
  hplNames : List Name
  gates : Gates

def unshare : Pass Unit Fresh.MadeMap phR {} where
  name := "unshare"
  Params := UnshareP
  params c _ := { wfStrict := c.flags.on .wfStrict, hplNames := c.pre.hplNames, gates := gates [.unshare] c }
  run prm _ p0 := do
    if let .error why := Wf.check true p0 then throw (.msg s!"leaner: internal: the imported IR is not well formed: {why} (report this)")
    if prm.wfStrict then
      if let some why := Wf.tables p0 then throw (.msg s!"leaner: internal: the imported IR is not well formed: {why} (report this)")
    let p0 := { p0 with taken := (p0.decls.filter (·.made.isEmpty)).map (·.name) ++ prm.hplNames }
    return (.out (if prm.gates.off .unshare then p0 else Sink.unshare p0), Fresh.madeOf p0.decls)

def sink : Pass Unit Unit phU phU where
  name := "sink"
  enabled c := !c.flags.off .sink
  finish := .snapS
  run _ _ p := return (.out (Sink.program p), ())

end Hpl.Pipeline.Passes
