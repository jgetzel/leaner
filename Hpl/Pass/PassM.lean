module

public import Hpl.Spec.Pipeline
public import Hpl.Base.Options
public import Hpl.Front.Fresh
public import Hpl.Pass.UniqueTypes
public import Hpl.Base.Fail
public import Hpl.Pass.PassTypes
public import Hpl.Pass.Fuse.Event
public import Hpl.Pass.ConstEval.Event
import Hpl.Front.IRKey
import Hpl.Front.Rep
import Hpl.Pass.Prune

public section

namespace Hpl.Driver

deriving instance Hashable for Pre

end Hpl.Driver

namespace Hpl.PassCache
open Lean

structure Reads where
  generated : Array (Name × Name) := #[]
  reads : Array Name := #[]
  names : Array Name := #[]
  bases : Array Name := #[]
  joins : Array Name := #[]
  edges : Array Name := #[]

end Hpl.PassCache

namespace Hpl.Pipeline
open Lean Hpl Hpl.Driver

inductive Err where
  | msg (s : String)
  | fail (f : Fail)
  | diags (ds : List Diag) (ctx : Option Program) (footer : String)
  | unique (ds : List Diag) (ctx : Option Program) (footer : String)
  | retry (back : Array (Name × String))

def retryText : String := "leaner: csimp-logical: retry"

def Err.text : Err → String
  | .msg s => s
  | .fail f => f.text
  | .diags _ _ f | .unique _ _ f => f
  | .retry _ => retryText

def Err.fail? : Err → Option Fail
  | .msg s => Fail.ofText? s
  | .fail f => some f
  | .diags .. | .unique .. | .retry _ => none

inductive InlineAt where
  | main | late | libcall
  deriving DecidableEq, Hashable, Repr

inductive Events where
  | consteval (es : Array ConstEval.Event)
  | fuse (es : Array Fuse.Event)
  | closure (es : Array Closure.Event)
  | callpat (es : Array CallPat.Event)
  | argproj (es : Array ArgProj.Event)
  | late (es : Array Late.Event)
  | version (es : Array Version.Event)
  | refcell (report : RefCell.Report)
  | counters (es : Array Hoist.CounterEvent)
  | hoistUnique (es : Array Hoist.UniqueEvent)
  | take (es : Array Take.Event)
  | redirect (es : Array Import.LateEvent)
  | inline (stage : InlineAt) (es : Array Inline.Event)

inductive Item where
  | lines (ls : Array String)
  | linesAs (label : String) (ls : Array String)
  | events (es : Events)
  | unique (r : Unique.Result)
  | warn (ds : List Diag)
  | survey (p : Program)

abbrev LogM := ExceptT Err (StateM (Array Item))

namespace LogM

def item (i : Item) : LogM Unit := modify (·.push i)

def tell (ls : Array String) : LogM Unit := item (.lines ls)

def emit (label : String) (ls : Array String) : LogM Unit := item (.linesAs label ls)

def events (es : Events) : LogM Unit := item (.events es)

def reported {α : Type} (pack : α → Events) (r : Program × α) : LogM Program := do
  events (pack r.2)
  return r.1

def logged (r : Program × Array String) : LogM Program := do
  tell r.2
  return r.1

def ofExcept {α} (r : Except String α) : LogM α := match r with
  | .ok a => pure a
  | .error e => throw (.msg e)

def checkedAround {α} (p : Program) (pass : Program → Except String (Program × α))
    (ren : (Name → Name) → α → α := fun _ a => a) : LogM (Program × α) := do
  let (q, a) := Fresh.around p (fun _ p => match pass p with
    | .ok (q, a) => (q, Except.ok a)
    | .error e => (p, .error e)) (fun r a => a.map (ren r))
  return (q, ← ofExcept a)

def run {α} (x : LogM α) : Except Err α × Array Item := Id.run ((ExceptT.run x).run #[])

end LogM

inductive Step where
  | out (p : Program)
  | skip

@[expose] def phR : Phase := { raw := true }
@[expose] def phN : Phase := { narrowed := true }
@[expose] def phU : Phase := { narrowed := true, intWord := true }
@[expose] def phC : Phase := { narrowed := true, intWord := true, counted := true }
@[expose] def phF : Phase := { narrowed := true, intWord := true, counted := true, facts := true }

inductive Finish (ph : Phase) where
  | note
  | snap (named : ph.raw = false := by decide)
  | snapS (named : ph.raw = false := by decide)

structure At (ph : Phase) where
  private mk ::
  prog : Program
  private stable : Bool

def At.checked {ph : Phase} (p : Program) : Except String (At ph) :=
  p.checked.map fun q => ⟨q, false⟩

def At.rephase {pin pout : Phase} (p : At pin) : At pout := ⟨p.prog, p.stable⟩

def At.prune {ph : Phase} (p : At ph) : At ph := ⟨Check.pruneProgram p.prog, p.stable⟩

def At.settle {ph : Phase} (p : At ph) : Except (Name × Var × String) (At ph) :=
  if p.stable then .ok p else
  p.prog.settle?.map fun
    | none => ⟨p.prog, true⟩
    | some q => ⟨q, false⟩

structure Pass (In Out : Type) (pin pout : Phase) where
  name : String
  label : String := name
  Params : Type := Unit
  params : Cfg → Options.TestOpts → Params := by exact fun _ _ => ()
  enabled : Cfg → Bool := fun _ => true
  off : Out := by exact default
  finish : Finish pout := .note
  run : Params → In → Program → LogM (Step × Out)

inductive When where
  | early | late
  deriving DecidableEq, Hashable, Repr

def Pass.stepAt {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout) (c : Cfg) (t : Options.TestOpts) (i : In) (p : At pin) :
    LogM (Option (At pout) × Out) := do
  if !P.enabled c then return (some p.rephase, P.off)
  let (s, o) ← P.run (P.params c t) i p.prog
  match s with
  | .skip => return (none, o)
  | .out q =>
    match At.checked (ph := pout) q with
    | .error why => throw (.msg s!"leaner: internal: after pass {P.name}: {why} (report this)")
    | .ok q => return (some q, o)

def Cfg.checkExts (c : Cfg) (p : Program) : Except Err Unit := do
  if let some n := (NameIndex.build ExtFn.name c.pre.supplied ExtFn.identical).duplicate? then
    throw (.msg s!"leaner: conflicting external entries for `{n}` in pass inputs")
  for e in c.pre.bakeExts do
    if let some old := p.ext? e.name then
      unless old.identical e do throw (.msg s!"leaner: conflicting external entries for `{e.name}` in constant inputs")

def Pass.step {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout) (c : Cfg) (t : Options.TestOpts) (i : In) (p : Program) :
    Except Err (Step × Out) × Array Item :=
  LogM.run do
    let p ← match At.checked (ph := pin) p with
      | .error why => throw (.msg s!"leaner: before pass {P.name}: {why}")
      | .ok p => pure p
    if let .error why := c.checkExts p.prog then throw why
    let (q, o) ← P.stepAt c t i p
    return ((match q with | some q => .out q.prog | none => .skip), o)

structure Gates where
  disabled : List Knob := []

def Gates.off (g : Gates) (k : Knob) : Bool := g.disabled.contains k

def gates (ks : List Knob) (c : Cfg) : Gates := { disabled := ks.filter c.flags.off }

end Hpl.Pipeline

namespace Hpl.Pipeline.Passes
open LogM

def hide : Pass Fresh.Hide Unit phR phR where
  name := "hide"
  run _ h p := return (if h.isEmpty then .skip else .out (Fresh.renAll h.name p), ())

def checkpoint (n : String) : Pass Unit Unit {} {} where
  name := n
  finish := .snapS
  run _ _ p := return (.out p, ())

structure RestoreIn where
  hide : Fresh.Hide
  notes : List Unbox.Note

def restore : Pass RestoreIn (List Unbox.Note) phC phC where
  name := "restore"
  run _ i p :=
    let h := i.hide
    return if h.isEmpty then (.skip, i.notes)
      else (.out (h.restore p), i.notes.map fun n => { n with decl := h.unname n.decl, msg := h.str n.msg })

end Hpl.Pipeline.Passes
