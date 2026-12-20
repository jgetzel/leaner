module

public import Hpl.Pass.PassTypes
public import Hpl.Pass.Fuse.Event
public import Hpl.Front.Layout.Memo

public section

namespace Hpl.Fuse

def Why.render : Why → String
  | .blank => ""
  | .text s | .listMismatch s => s
  | .builder => "the producer or the consumer takes a list builder"
  | .noList => "the producer starts no list empty"
  | .noArray => "the producer starts no array empty"
  | .returnsOther => "the producer returns another value"
  | .zReturnsOther => "rule Z: the pulled producer returns another value"
  | .resultUsesArray => "the consumer's result uses the array"
  | .consumerUsesArray => "the consumer uses the array or its bound otherwise"
  | .earlyExit => "the consumer's step returns (early exit) and the producer may panic or not terminate"
  | .listLayout => "the list has hpl's layout (scalar fields inline), the builder makes Lean's cells"
  | .calls g => s!"the consumer calls {g}, which may panic or not terminate, and so may the producer"
  | .effect op closure =>
    let e := if closure then "a closure application" else (op.map toString).getD "?"
    s!"the consumer's step may have an effect ({e}), and so may the producer"
  | .missingTail g => s!"the consumer passes the tail to {g}, which is no function of the program"
  | .tail g w => s!"the consumer passes the tail to {g}, no list consumer{if w.isBlank then "" else s!": {w.render}"}"
  | .notMap w => s!"producer: {w.render}; not map's loop either"
  | .fromArray a b => s!"{a.render}; from another array: {b.render}"
  | .reversedPush r p => s!"reversed accumulator: {r.render}; push loop: {p.render}"
  | .threeWays r p g => s!"reversed accumulator: {r.render}; push loop: {p.render}; guarded: {g.render}"

end Hpl.Fuse

namespace Hpl.Miss
open Lean

inductive Pass where
  | fuse | sum | version | hoist | callpat | argproj | refcell | closure | late | layout | shape
  deriving Inhabited, DecidableEq, Repr

def Pass.text : Pass → String
  | .fuse => "fuse"
  | .sum => "sum"
  | .version => "version"
  | .hoist => "hoist"
  | .callpat => "callpat"
  | .argproj => "argproj"
  | .refcell => "refcell"
  | .closure => "closure"
  | .late => "late"
  | .layout => "layout"
  | .shape => "shape"

private def slugId (pass : Pass) (text : String) : String :=
  let ws := (text.map fun c => if c.isAlphanum then c.toLower else ' ').splitOn " " |>.filter fun w =>
    !w.isEmpty && !w.all Char.isDigit
  s!"{pass.text}.{"-".intercalate (ws.take 5)}"

inductive Reason where
  | fuseResultUsesArray
  | fuseProducerReturnsOther
  | fuseConsumerUsesArray
  | fuseEarlyExit
  | fuseListLayout
  | fuseUnpaired
  | fuseOther (why : Fuse.Why)
  | sumRecursive
  | callpatAnnotated
  | closureNotCompiled
  | argprojFieldUnread
  | lateNotBlind
  | lateDefinesArgument
  | lateContainerUsed
  | latePrintOrder
  | lateNotCertain
  | layoutConvertInLoop
  | layoutCallerLeanLayout
  | layoutLeanCall
  | inplaceFindThenInsert
  | hoistCloneCall
  | other (id : String)
  deriving Inhabited, DecidableEq, Repr

def Reason.id : Reason → String
  | .fuseResultUsesArray => "fuse.result-uses-array"
  | .fuseProducerReturnsOther => "fuse.producer-returns-other"
  | .fuseConsumerUsesArray => "fuse.consumer-uses-array"
  | .fuseEarlyExit => "fuse.early-exit"
  | .fuseListLayout => "fuse.list-layout"
  | .fuseUnpaired => "fuse.unpaired"
  | .fuseOther w => slugId .fuse w.render
  | .sumRecursive => "sum.recursive"
  | .callpatAnnotated => "callpat.annotated"
  | .closureNotCompiled => "closure.not-compiled"
  | .argprojFieldUnread => "argproj.field-unread"
  | .lateNotBlind => "late.not-blind"
  | .lateDefinesArgument => "late.defines-argument"
  | .lateContainerUsed => "late.container-used"
  | .latePrintOrder => "late.print-order"
  | .lateNotCertain => "late.not-certain"
  | .layoutConvertInLoop => "layout.convert-in-loop"
  | .layoutCallerLeanLayout => "layout.caller-lean-layout"
  | .layoutLeanCall => "layout.lean-call"
  | .inplaceFindThenInsert => "inplace.find-then-insert"
  | .hoistCloneCall => "hoist.called-directly-by-another-function"
  | .other s => s

def Reason.named : List Reason :=
  [.fuseResultUsesArray, .fuseProducerReturnsOther, .fuseConsumerUsesArray, .fuseEarlyExit, .fuseListLayout, .fuseUnpaired,
   .sumRecursive, .callpatAnnotated, .closureNotCompiled, .argprojFieldUnread, .lateNotBlind, .lateDefinesArgument,
   .lateContainerUsed, .latePrintOrder, .lateNotCertain, .layoutConvertInLoop, .layoutCallerLeanLayout, .layoutLeanCall,
   .inplaceFindThenInsert, .hoistCloneCall]

def Reason.ofId (s : String) : Reason :=
  match named.find? (·.id == s) with
  | some r => r
  | none => .other s

def Reason.rank : Reason → Nat
  | .layoutLeanCall => 0
  | .layoutCallerLeanLayout => 1
  | .fuseOther _ => 3
  | r =>
    let areas : List (String × Nat) := [("layout.", 2), ("fuse.", 3), ("reuse.", 4), ("unique.", 5), ("sum.", 9), ("hoist.", 9)]
    ((areas.find? fun (a, _) => r.id.startsWith a).map (·.2)).getD 7

def Reason.fix? : Reason → Option String
  | .fuseResultUsesArray => some "produce a value that does not need the array, or build it once and loop over it"
  | .fuseConsumerUsesArray => some "read the array only by index in the loop"
  | .fuseProducerReturnsOther => some "make the producer's loop return only the array it builds"
  | .fuseEarlyExit => some "bound the producer"
  | .fuseListLayout => some "use an Array, or keep the list out of the fused loop"
  | .sumRecursive => some "use an Array or a flat structure on the hot path"
  | .layoutLeanCall => some "call a function hpl compiles, or test the list by pattern match"
  | .layoutCallerLeanLayout => some "fix the caller named in the detail"
  | .layoutConvertInLoop => some "move the conversion out of the loop"
  | .hoistCloneCall => some "call the function through its entry, not the clone"
  | _ => none

structure Miss where
  pass : Pass
  fn : Name
  subject : String
  reason : Reason
  detail : String
  deriving Inhabited

def closureDetail : Closure.Reason → String
  | .arity n fixed applied => s!"arity={n} fixed={fixed} applied={applied}"
  | .notCompiled => "not compiled by hpl"
  | .unknown => "closure not built in this function"
  | .candidates n cap => s!"{n} candidates (at most {cap} are guarded)"
  | .partialFlow dropped n cap => s!"{dropped} of {n} candidates (past {cap}, only exact-flow ones are guarded)"

def ofClosure (restore : Name → Name) : Closure.Event → Option Miss
  | .site caller x (.kept g why) => do
    let reason : Reason ← match why with
      | .unknown => none
      | .notCompiled => some .closureNotCompiled
      | .arity .. => some (.other "closure.arity-fixed-applied")
      | .candidates .. => some (.other "closure.candidates-at-most-are-guarded")
      | .partialFlow .. => some (.other "closure.of-candidates-past-only-exact")
    return { pass := .closure, fn := restore caller, subject := s!"x_{x},{(g.map (toString ∘ restore)).getD "?"}",
             reason, detail := closureDetail why }
  | _ => none

def callPatDetail : CallPat.Reason → String
  | .annotated => "annotated function"
  | .depth n => s!"pattern deeper than the originating call's ({n})"
  | .copies n => s!"{n} copies of the function exist"

def ofCallPat (restore : Name → Name) (text : String → String) (e : CallPat.Event) : Option Miss := do
  let .kept why := e.outcome | none
  let reason : Reason := match why with
    | .annotated => .callpatAnnotated
    | .depth _ => .other "callpat.pattern-deeper-than-the-originating"
    | .copies _ => .other "callpat.copies-of-the-function-exist"
  return { pass := .callpat, fn := restore e.caller, subject := s!"x_{e.x},{restore e.callee}",
           reason, detail := s!"{callPatDetail why} pattern={text e.pattern}" }

def fuseReason (why : Fuse.Why) : Option Reason :=
  let combine (a b : Option Reason) : Option Reason :=
    match a, b with
    | none, _ | _, none => none
    | some (.fuseOther _), r => r
    | r, _ => r
  let nested : Option Reason := match why with
    | .listMismatch _ => none
    | .resultUsesArray => some .fuseResultUsesArray
    | .returnsOther => some .fuseProducerReturnsOther
    | .consumerUsesArray => some .fuseConsumerUsesArray
    | .earlyExit => some .fuseEarlyExit
    | .listLayout => some .fuseListLayout
    | .notMap w | .tail _ w => fuseReason w
    | .fromArray a b | .reversedPush a b => combine (fuseReason a) (fuseReason b)
    | .threeWays a b c => combine (combine (fuseReason a) (fuseReason b)) (fuseReason c)
    | _ => some (.fuseOther why)
  match nested with
  | some (.fuseOther _) => some (.fuseOther why)
  | r => r

def sumReason : Layout.SumWhy → Reason
  | .recursive | .recField _ => .sumRecursive
  | .size .. => .other "sum.size"
  | .anyField => .other "sum.lcany-field"
  | .unknownField => .other "sum.unknown-field"
  | .unavailable why => .other (slugId .sum why)

def ofFuse (s : Fuse.Site) : Option Miss := do
  let .kept why := s.outcome | none
  let reason ← fuseReason why
  let subject := ",".intercalate ([s!"x_{s.x}", s.producer.toString] ++ s.consumer.toList.map toString)
  return { pass := .fuse, fn := s.caller, subject, reason, detail := why.render }

def argProjDetail := "a field the copy takes is not read in scope of the call"

def ofArgProj (restore : Name → Name) : ArgProj.Event → Option Miss
  | .fieldUnread f x g =>
    some { pass := .argproj, fn := restore f, subject := s!"x_{x},{restore g}", reason := .argprojFieldUnread, detail := argProjDetail }
  | .projected .. => none

def lateDetail : Late.Reason → String
  | .notBlind why => s!"not blind: {why}"
  | .definesArgument x => s!"x_{x} defines an argument of the write"
  | .containerUsed x => s!"x_{x} uses the container or a key"
  | .printOrder x why => s!"x_{x} may print or not end, and so may the walk ({why})"
  | .notCertain x => s!"the write is not on every path from x_{x}"

def ofLate (restore : Name → Name) (text : String → String) : Late.Event → Option Miss
  | .kept f g why =>
    let reason : Reason := match why with
      | .notBlind _ => .lateNotBlind
      | .definesArgument _ => .lateDefinesArgument
      | .containerUsed _ => .lateContainerUsed
      | .printOrder .. => .latePrintOrder
      | .notCertain _ => .lateNotCertain
    some { pass := .late, fn := restore f, subject := toString (restore g), reason, detail := text (lateDetail why) }
  | .split .. => none

def versionDetail : Version.Reason → String
  | .noNat => "no Nat operation kept, so none can be narrowed"
  | .noBound => "no bound tried"
  | .noGain hoisted before after => s!"no check hoisted and no Nat operation narrowed (hoisted={hoisted} kept={before}->{after}); a guard would buy nothing"
  | .missingSize g => s!"missing size primitive {g}"

def ofVersion (restore : Name → Name) (text : String → String) : Version.Event → Option Miss
  | .kept _ (.noGain ..) => none
  | .kept f why =>
    let detail := text (versionDetail why)
    some { pass := .version, fn := restore f, subject := "", reason := .other (slugId .version detail), detail }
  | .versioned .. | .unpacked .. | .escapes .. => none

def refCellDetail : RefCell.Reason → String
  | .conflict a b => s!"used at {a.show} and at {b.show}"
  | .noCell v t => s!"its content x_{v} is a {t.show}, which has no cell"
  | .noType v => s!"its content x_{v} has no by-value type"
  | .stored => "stored in a reference"
  | .prim f => s!"an argument of `{f}`"
  | .ctor => "stored in a constructor"
  | .closure => "passed to a closure"
  | .read => "read as a value"
  | .operation op => s!"an argument of {op}"
  | .jump => "passed to a join point"
  | .returned => "returned"
  | .counted => "counted"
  | .matched => "matched on"
  | .annotated g => s!"passed to `{g}`, an annotated function"
  | .passed g => s!"passed to `{g}`"

def refCellUndone := "undone: two structures named alike"

def ofRefCell (restore : Name → Name) (text : String → String) (undone : Bool) : RefCell.Event → Option Miss
  | .kept f x why =>
    let detail := text (refCellDetail why) ++ if undone then " " ++ refCellUndone else ""
    let reason : Reason := match why with
      | .annotated _ => .callpatAnnotated
      | _ => .other (slugId .refcell detail)
    some { pass := .refcell, fn := restore f, subject := s!"x_{x}", reason, detail }
  | .fuelOut | .call .. | .localCell .. => none

def cloneCallDetail := "called directly by another function (clone call)"

def ofCounter (restore : Name → Name) : Hoist.CounterEvent → Option Miss
  | .cloneCall f =>
    some { pass := .hoist, fn := restore f, subject := "counter", reason := .hoistCloneCall, detail := cloneCallDetail }
  | .narrowed .. | .join .. | .seeded .. => none

def ofHoistUnique (restore : Name → Name) (text : String → String) : Hoist.UniqueEvent → Option Miss
  | .kept f x why =>
    let detail := text why.text
    some { pass := .hoist, fn := restore f, subject := s!"unique,x_{x}", reason := .other (slugId .hoist detail), detail }
  | .hoisted .. | .reserve .. => none

def ofNote (n : Unbox.Note) : Option Miss := do
  let .conv _ (.body true) := n.kind | none
  return { pass := .layout, fn := n.decl, subject := if n.site == 0 then "-" else s!"x_{n.site}",
           reason := .layoutConvertInLoop, detail := n.msg }

def render (pos short : String) (m : Miss) (json : Bool) : String :=
  if json then (Json.mkObj [("record", "miss"), ("pos", pos), ("fn", m.fn.toString), ("short", short), ("pass", m.pass.text),
      ("reason", m.reason.id), ("subject", m.subject), ("sites", Json.arr #[]), ("detail", m.detail)]).compress
  else s!"{pos} miss {m.fn} {m.pass.text} {m.reason.id} subject={m.subject} sites= detail={m.detail}"

end Hpl.Miss
