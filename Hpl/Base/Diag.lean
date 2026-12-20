module


public section

set_option autoImplicit false

namespace Hpl

inductive Severity where
  | error
  | warning
  | note
  deriving Inhabited, DecidableEq, Repr

def Severity.text : Severity → String
  | .error => "error"
  | .warning => "warning"
  | .note => "note"

inductive Diag.Fix where
  | copy (node arg : String)
  | annotate (decl param ty : String)
  | attribute (decl text : String)
  | text (s : String)
  | remove (decl : String) (param : Option String) (what : String)
  deriving Inhabited, DecidableEq, Repr

def Diag.Fix.kind : Diag.Fix → String
  | .copy .. => "copy"
  | .annotate .. => "annotate"
  | .attribute .. => "attribute"
  | .text _ => "text"
  | .remove .. => "remove"

def Diag.Fix.fields : Diag.Fix → List (String × String)
  | .copy node arg => [("node", node), ("text", s!"copy {arg}")]
  | .annotate decl param ty => [("decl", decl), ("param", param), ("text", s!"({param} : unique {ty})")]
  | .attribute decl t => [("decl", decl), ("text", t)]
  | .text s => [("text", s)]
  | .remove decl param what => [("decl", decl)] ++ (param.map (("param", ·))).toList ++ [("what", what)]

def Diag.Fix.render : Diag.Fix → String
  | .copy node arg => s!"write `copy {arg}` at {node}"
  | .annotate decl param ty => s!"declare `({param} : unique {ty})` in `{decl}`"
  | .attribute decl t => s!"add `{t}` to `{decl}`"
  | .text s => s
  | .remove decl param what => s!"remove `{what}` from {(param.map (s!"parameter `{·}` of ")).getD ""}`{decl}`"

inductive DiagId where
  | shared (origin : String)
  | aliasedArg
  | usedAfterConsume
  | copyUnneeded
  | ownedUse
  | annotBorrowedUnique
  | annotValueType
  | annotAbiBorrowed
  | annotNeedsNoinline
  | annotNotCopyable
  | annotUnmapped
  | annotNested
  | annotUndescribed
  | noAllocAssumed
  | noAllocBignum
  | noAllocChecked
  | noAllocCall
  | noAllocCopy
  | noAllocAlloc
  | noAllocCold
  | noAllocBox
  | noAllocGrow
  | nbFree
  | nbCount
  | nbCall
  | nbAlloc
  | parCount
  | parEffect
  | parClosure
  | parCall
  | parCapture
  | parJoinDeep
  | parJoinMixed
  | expect (key : String)
  | fuseGone
  | fuseKept
  | unboxedType
  | unboxedConvert
  | foreignLayout
  deriving Inhabited, DecidableEq, Repr

def DiagId.text : DiagId → String
  | .shared o => s!"unique.shared.{o}"
  | .aliasedArg => "unique.aliased-arg"
  | .usedAfterConsume => "unique.used-after-consume"
  | .copyUnneeded => "unique.copy-unneeded"
  | .ownedUse => "borrow.owned-use"
  | .annotBorrowedUnique => "annot.borrowed-unique"
  | .annotValueType => "annot.value-type"
  | .annotAbiBorrowed => "annot.abi-borrowed"
  | .annotNeedsNoinline => "annot.needs-noinline"
  | .annotNotCopyable => "annot.not-copyable"
  | .annotUnmapped => "annot.unmapped"
  | .annotNested => "annot.nested"
  | .annotUndescribed => "annot.undescribed"
  | .noAllocAssumed => "no_alloc.assumed"
  | .noAllocBignum => "no_alloc.bignum"
  | .noAllocChecked => "no_alloc.checked"
  | .noAllocCall => "no_alloc.call"
  | .noAllocCopy => "no_alloc.copy"
  | .noAllocAlloc => "no_alloc.alloc"
  | .noAllocCold => "no_alloc.cold"
  | .noAllocBox => "no_alloc.box"
  | .noAllocGrow => "no_alloc.grow"
  | .nbFree => "nonblocking.free"
  | .nbCount => "nonblocking.count"
  | .nbCall => "nonblocking.call"
  | .nbAlloc => "nonblocking.alloc"
  | .parCount => "par.count"
  | .parEffect => "par.effect"
  | .parClosure => "par.closure"
  | .parCall => "par.call"
  | .parCapture => "par.capture"
  | .parJoinDeep => "par.join.deep"
  | .parJoinMixed => "par.join.mixed"
  | .expect k => s!"expect.{k}"
  | .fuseGone => "fuse.gone"
  | .fuseKept => "fuse.kept"
  | .unboxedType => "unboxed.type"
  | .unboxedConvert => "unboxed.convert"
  | .foreignLayout => "foreign.layout"

def DiagId.closed : List DiagId :=
  [.aliasedArg, .usedAfterConsume, .copyUnneeded, .ownedUse, .annotBorrowedUnique, .annotValueType, .annotAbiBorrowed,
   .annotNeedsNoinline, .annotNotCopyable, .annotUnmapped, .annotNested, .annotUndescribed, .noAllocAssumed, .noAllocBignum, .noAllocChecked,
   .noAllocCall, .noAllocCopy, .noAllocAlloc, .noAllocCold, .noAllocBox, .noAllocGrow, .nbFree, .nbCount, .nbCall, .nbAlloc,
   .parCount, .parEffect, .parClosure, .parCall, .parCapture, .parJoinDeep, .parJoinMixed, .fuseGone, .fuseKept,
   .unboxedType, .unboxedConvert, .foreignLayout]

def DiagId.ofText? (s : String) : Option DiagId :=
  match closed.find? (·.text == s) with
  | some i => some i
  | none =>
    match s.dropPrefix? "unique.shared.", s.dropPrefix? "expect." with
    | some o, _ => some (.shared o.toString)
    | _, some k => some (.expect k.toString)
    | none, none => none

structure Diag where
  id : DiagId
  fn : Lean.Name
  node : Option Nat := none
  var : Option (String × Option String) := none
  msg : String
  other : Option (String × String) := none
  fix : Diag.Fix
  hint : Option String := none
  severity : Severity := .error
  site : Option String := none
  deriving Inhabited

def Diag.label (d : Diag) : String := d.site.getD s!"{d.fn}@{d.node.getD 0}"

def Diag.dropTwins (baseOf : Lean.Name → Lean.Name) (ds : List Diag) : List Diag :=
  ds.filter fun d => let b := baseOf d.fn; b == d.fn || !ds.any fun e => e.fn == b && e.id == d.id && e.node == d.node

end Hpl
