module

public import Hpl.Pass.PassM
import Hpl.Front.Import.RtEntry
public import Hpl.Front.Prim
import Hpl.Front.PrimSym
public import Hpl.Base.Target
import Gear.Dedup
import Std.Data.HashMap.AdditionalOperations
public import Hpl.Front.Codec
public import Hpl.Front.PrimSym
import Hpl.Front.Import.Clone
open Gear (dedup)

public section

open Lean

namespace Hpl.Import

structure LateResult where
  prog : Program
  log : Array LateEvent := #[]
  sent : Bool := false

def sendLate (copies : Std.HashMap Name Name) (to? : Std.HashMap Var Ty → Name → List Var → Option Name) (why : List String → String)
    (p : Hpl.Program) : LateResult := Id.run do
  if copies.isEmpty then return { prog := p }
  let defs : Std.HashSet Name := p.decls.foldl (·.insert ·.name) {}
  let mut log : Array LateEvent := #[]
  let mut sent := false
  let mut decls := #[]
  for d in p.decls do
    let ws := d.wants
    let rewrite : StateM (Array (Name × List Var × Bool)) Hpl.Code := Code.rewriteM (Hpl.Code.Hooks.toRewrite {
      «let» := fun _ x t ct e _ k => do
        let .prim g xs := e | return .let x t ct e (← k)
        unless copies.contains g do return .let x t ct e (← k)
        let args := xs.map (·.var)
        let target := to? ws g args
        modify (·.push (g, args, target.isSome))
        let some copy := target | return .let x t ct e (← k)
        return .let x t false (.call copy xs) (← k) }) () d.body
    let (body, sites) := rewrite.run #[]
    let calls := sites.toList
    let changed := sites.any (·.2.2)
    for g in dedup (calls.map (·.1)) do
      let mine := calls.filter (·.1 == g)
      let n := mine.countP (·.2.2)
      if n > 0 then log := log.push (.sent d.name g n (copies.getD g g))
      if n < mine.length then
        let hint := (mine.flatMap (·.2.1)).filterMap (ws[·]?) |>.map (·.show) |> dedup
        let reason := if defs.contains (copies.getD g g) then why hint else "no copy in the program"
        log := log.push (.kept d.name g (mine.length - n) reason)
    sent := sent || changed
    decls := decls.push (if changed then { d with body } else d)
  return { prog := if sent then p.withDecls decls.toList else p, log, sent }

def lateCalls (copies : Std.HashMap Name (Name × AOp)) (p : Hpl.Program) : LateResult :=
  if copies.isEmpty then { prog := p } else
  let defs : Std.HashSet Name := p.decls.foldl (·.insert ·.name) {}
  let lean (ws : Std.HashMap Var Ty) (op : AOp) (xs : List Var) : Bool := xs.all fun x => match ws[x]? with
    | some (.arr e) => !e.elemPlace.supports op
    | _ => true
  let to? (ws : Std.HashMap Var Ty) (g : Name) (xs : List Var) : Option Name := do
    let (c, op) ← copies[g]?
    guard (defs.contains c && lean ws op xs)
    return c
  sendLate (copies.map fun _ (c, _) => c) to? (fun hint => s!"an argument in hpl's layout ({", ".intercalate hint})") p

def lateInstCalls (copies : Std.HashMap Name (Array (Name × Array (Option Ty)))) (p : Hpl.Program) : LateResult :=
  if copies.isEmpty then { prog := p } else
  let defs : Std.HashSet Name := p.decls.foldl (·.insert ·.name) {}
  let to? (ws : Std.HashMap Var Ty) (g : Name) (xs : List Var) : Option Name := ((copies.getD g #[]).find? fun (c, a) =>
    defs.contains c && a.size == xs.length && (a.toList.zip xs).all (fun (t?, x) => t?.all (ws[x]? == some ·))).map (·.1)
  sendLate (copies.fold (fun m g cs => match cs[0]? with | some (c, _) => m.insert g c | none => m) {}) to?
    (fun hint => s!"an argument not in the copy's layout{if hint.isEmpty then "" else s!" ({", ".intercalate hint})"}") p

def rtRanges (isRange : Name → Bool) (c : Hpl.Code) : List Var := c.collect fun
  | .let x _ _ (.prim g _) _ => if isRange g then [x] else []
  | _ => []

def rtAppended (isApp : Name → Bool) (c : Hpl.Code) : List Var := c.collect fun
  | .let _ _ _ (.prim g xs) _ => if isApp g && xs.length == 2 then [xs[1]!.var] else []
  | _ => []

def mapPrimsAt (f : Var → Name → List Operand → Option Hpl.Expr) (c : Hpl.Code) : Hpl.Code := c.rewriteLets fun x e => match e with
  | .prim g xs => f x g xs
  | _ => none

def rtRedirect (p : Program) (only : Name → String → Bool) (hpl : Bool := false) (rt : Bool := true) : Program :=
  let all := Prim.redirects (·.on hpl rt)
  let arity : Std.HashMap Name Nat := p.decls.foldl (fun m d => if all.any (·.2 == d.name) then m.insert d.name d.formals.length else m) {}
  if arity.isEmpty then p else
  let to : Std.HashMap Name Name := p.exts.foldl (fun m e => match e.kind with
    | .standard c => match all.lookup c with
      | some r => if arity.contains r && only e.name c && !(Prim.checked.lookup c).isSome then m.insert e.name r else m
      | none => m
    | _ => m) {}
  if to.isEmpty then p else
  let strings : Std.HashMap Name StrOp := p.exts.foldl (fun m e => match e.standardOp? with
    | some (.str o) => m.insertIfNew e.name o
    | _ => m) {}
  let kept : Std.HashMap Name (List Bool) := p.exts.foldl (fun m e => m.insert e.name (e.params.map (!·.erased))) {}
  let drop (g : Name) (xs : List Operand) : List Operand :=
    match kept[g]? with
    | some ks => if ks.length == xs.length then (xs.zip ks).filterMap fun (x, k) => if k then some x else none else xs
    | none => xs
  let papTo (g : Name) (sym : String) (n : Nat) (xs : List Operand) : Option Hpl.Expr := (to[g]?).bind fun r =>
    let ks := kept[g]?.getD []
    if ks.all id && xs.length ≤ ks.length && ks.length ≤ n && arity[r]? == some ks.length then some (.pap r sym n xs) else none
  (p.mapDecls fun d =>
      let isOp (o : StrOp) (g : Name) : Bool := strings[g]? == some o
      let rs := rtRanges (isOp .extract) d.body
      let apps := rtAppended (isOp .append) d.body
      let body := mapPrimsAt (fun x g xs =>
        if isOp .append g && xs.length == 2 && rs.contains xs[1]!.var then none else
        if isOp .extract g && apps.contains x then none else
        (to[g]?).bind fun r => let ys := if arity[r]? == some xs.length then xs else drop g xs
          if arity[r]? == some ys.length then some (.call r ys) else none) d.body
      { d with body := if hpl then mapPapsWith papTo body else body })

def platformFold (tests : List (String × Target.PlatformValue)) (p : Program) : Program :=
  let vals : List (String × Hpl.Lit) := tests.map fun (c, v) =>
    (c, match v with | .nat n => .nat n | .flag b => .bool b)
  let to : Std.HashMap Name Hpl.Lit := p.exts.foldl (fun m e => match e.kind with
    | .standard c => match vals.lookup c with | some l => m.insert e.name l | none => m
    | _ => m) {}
  if to.isEmpty then p else
  p.mapDecls fun d => { d with body := mapPrims (fun g _ => (to[g]?).map .lit) d.body }

def mapPrimLets (f : Var → Place.TL → Name → List Operand → Hpl.Code → Option Hpl.Code) (c : Hpl.Code) : Hpl.Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match e with
    | .prim g xs => (f x t g xs k).getD (.let x t ct e k)
    | _ => .let x t ct e k }) () c

def rtRedirectChecked (p : Program) (keep : String → Bool) : Program :=
  let defs : Std.HashMap Name Hpl.Decl := p.decls.foldl (fun m d => if Prim.checkedDefs.contains d.name then m.insert d.name d else m) {}
  if defs.isEmpty then p else
  let to : Std.HashMap Name (String × Nat × Name × List (Option Bool)) := p.exts.foldl (fun m e => match e.kind with
    | .standard c => match Prim.checked.lookup c, (Prim.redirect? (· == Prim.When.rt) c).bind (defs[·]?) with
      | some i, some r =>
        let eps := e.params.filter (!·.erased)
        if eps.length != r.formals.length then m else
        let rc := (eps.zip r.formals).map fun (ep, q) =>
          if q.tl.lay.isObj && ep.borrow != q.borrowed then some q.borrowed else none
        m.insert e.name (c, i, r.name, rc)
      | _, _ => m
    | _ => m) {}
  (p.mapDecls fun d => { d with body := mapPrimLets (fun x t g xs k => (to[g]?).bind fun (c, i, r, rc) =>
      if rc.length != xs.length || (d.writes.at? x (.prim g xs)).any (fun w => xs[i]?.any (·.var == w.target) && keep c) then none else
      let k := (xs.zip rc).foldr (fun (y, a) k => if a == some true then .dec y.var k else k) k
      let call : Hpl.Code := .let x t false (.call r xs) k
      some ((xs.zip rc).foldr (fun (y, a) k => if a == some false then .inc y.var 1 k else k) call)) d.body })

end Hpl.Import

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def lateCallsRun (w : When) (lates : List (Name × Name)) (p : Program) : LogM (Program × Bool) := do
  let r := Import.lateCalls (Prim.arrayCopies lates (updatesOnly := w == .early)) p
  events (.redirect r.log)
  return (r.prog, r.sent)

def lateCallsEarly : Pass Unit Unit {} {} where
  name := "libcall-early"
  label := "libcall"
  Params := List (Name × Name)
  params c _ := c.pre.lateCopies
  enabled c := !c.flags.off .libcall
  run lates _ p := do return (.out (← lateCallsRun .early lates p).1, ())

def lateCallsLate : Pass Unit Bool {} {} where
  name := "libcall-late"
  Params := List (Name × Name)
  params c _ := c.pre.lateCopies
  enabled c := !c.flags.off .libcall
  run lates _ p := do
    let (q, sent) ← lateCallsRun .late lates p
    return (.out q, sent)

def libcallInst : Pass Unit Unit {} {} where
  name := "libcall-inst"
  label := "libcall-late"
  Params := List (Name × Array (Name × Array (Option Ty)))
  params c _ := c.pre.lateInstCopies
  enabled c := !c.flags.off .libcall
  run := fun linst _ p => do
    let r := Import.lateInstCalls (Std.HashMap.ofList linst) p
    events (.redirect r.log)
    return (.out r.prog, ())

abbrev RtlibParams := Bool × Bool × Target.Target × List Name

def rtlibParams (c : Cfg) : RtlibParams :=
  let pending := if !c.flags.off .fuse then Import.lateInst.map (·.1)
    else if c.flags.off .libcall then [] else c.pre.lateInstCopies.map (·.1)
  (c.pre.rtHpl, !c.flags.off .rtlib, c.flags.targetOrHost, pending)

def rtlibProgram (w : When) (args : RtlibParams) (p : Program) : Program :=
  let (rtHpl, rt, target, pending) := args
  let pending := Std.HashSet.ofList pending
  let late (n : Name) (sym : String) := Prim.late sym || pending.contains n
  match w with
  | .early =>
    let p := Import.rtRedirect p (fun n sym => !late n sym) rtHpl rt
    if rtHpl then Import.platformFold target.platformTests p else p
  | .late => Import.rtRedirect p late rtHpl rt

def rtlibEarly : Pass Unit Unit {} {} where
  name := "rtlib"
  Params := RtlibParams
  params c _ := rtlibParams c
  run := fun args _ p => return (.out (rtlibProgram .early args p), ())

def rtlibLate : Pass Unit Unit phN phN where
  name := "rtlib-late"
  Params := RtlibParams
  params c _ := rtlibParams c
  run := fun args _ p => return (.out (rtlibProgram .late args p), ())

end Hpl.Pipeline.Passes
