module

public import Hpl.Pass.Unique
public import Lean.CoreM
import Lean.Meta.Tactic.TryThis

public section

open Lean Elab Meta.Tactic.TryThis

namespace Hpl.EditorHints

private def isIdChar (c : Char) : Bool := Lean.isIdRest c || c == '.'

private def offsets (src : String) : Array Nat := Id.run do
  let mut o := #[]; let mut b := 0
  for c in src.toList do o := o.push b; b := b + c.utf8Size
  return o.push b

private def words (cs : Array Char) (lo hi : Nat) (w : String) : List Nat :=
  let wc := w.toList.toArray
  (List.range (hi - lo)).filterMap fun k =>
    let i := lo + k
    if i + wc.size ≤ hi && (List.range wc.size).all (fun j => cs[i + j]! == wc[j]!) && (i == 0 || !isIdChar cs[i - 1]!)
        && (i + wc.size ≥ cs.size || !(isIdChar cs[i + wc.size]! && cs[i + wc.size]! != '.')) then some i else none

private def colonAfter (cs : Array Char) (e hi : Nat) : Option Nat := Id.run do
  let mut i := e
  while i < hi && (cs[i]!.isWhitespace || isIdChar cs[i]!) do i := i + 1
  if i < hi && cs[i]! == ':' && cs[i + 1]? != some '=' then some i else none

private def findBinder (cs : Array Char) (lo hi : Nat) (p : String) : Option (Nat × Nat × Nat) := do
  let w ← (words cs lo hi p).find? fun i => (colonAfter cs (i + p.length) hi).isSome &&
    (Id.run do
      let mut j := i
      while j > lo && (cs[j - 1]!.isWhitespace || isIdChar cs[j - 1]!) do j := j - 1
      return j > lo && "({[⦃".contains cs[j - 1]!)
  let c ← colonAfter cs (w + p.length) hi
  let mut s := c + 1
  while s < hi && cs[s]!.isWhitespace do s := s + 1
  let mut d := 0; let mut e := s
  while e < hi do
    let ch := cs[e]!
    if ")}]⦄".contains ch then
      if d == 0 then break else d := d - 1
    else if "({[⦃".contains ch then d := d + 1
    e := e + 1
  some (w + p.length, s, e)

private def synth (a b : Nat) : Syntax := Syntax.ofRange ⟨⟨a⟩, ⟨b⟩⟩

private def declSrc (fn : Name) : CoreM (Option (Array Char × Array Nat × Nat × Nat)) := do
  let env ← getEnv
  unless (env.getModuleIdxFor? fn).isNone do return none
  let some r ← findDeclarationRanges? fn | return none
  let fm ← getFileMap
  let cs := fm.source.toList.toArray
  let off := offsets fm.source
  let ix (p : Position) : Nat := ((off.findIdx? (· ≥ (fm.ofPosition p).byteIdx)).getD cs.size)
  return some (cs, off, ix r.range.pos, ix r.range.endPos)

def inlay (ures : Unique.Result) : CoreM Nat := do
  let mut n := 0
  let mut seen : List (Name × String) := []
  for f in ures.facts do
    if f.node != 0 || f.name.isEmpty || seen.contains (f.fn, f.name) then continue
    seen := (f.fn, f.name) :: seen
    let some (cs, off, lo, hi) ← declSrc f.fn | continue
    let some (e, _, _) := findBinder cs lo hi f.name | continue
    let pos := off[e]!
    let tip := s!"leaner: {f.name} is {f.kind}: {f.why}"
    let lab := s!" <{f.kind}>"
    let info : Elab.InlayHintInfo := { position := ⟨pos⟩, label := .name lab, kind? := some .type, tooltip? := some tip }
    pushInfoLeaf <| .ofCustomInfo (Elab.InlayHint.toCustomInfo { lctx := {}, toInlayHintInfo := info })
    n := n + 1
  return n

def fixes (ref : Syntax) (ds : Array Diag) : CoreM Nat := do
  let mut n := 0
  for d in ds do
    match d.fix with
    | .annotate decl p _ =>
      let some (cs, off, lo, hi) ← declSrc decl.toName | continue
      let some (_, s, e) := findBinder cs lo hi p | continue
      let t := String.ofList (cs.extract s e).toList
      let t' := if t.any Char.isWhitespace then s!"({t})" else t
      addSuggestion ref { suggestion := s!"unique {t'}" } (origSpan? := some (synth off[s]! off[e]!)) (header := s!"hpl[{d.id.text}]:")
        (codeActionPrefix? := s!"leaner: declare `{p}` unique: ")
      n := n + 1
    | .copy node nm =>
      let some (cs, off, lo, hi) ← declSrc ((node.splitOn "@").head!.toName) | continue
      for i in (words cs lo hi nm).filter (fun i => (colonAfter cs (i + nm.length) hi).isNone) |>.take 6 do
        addSuggestion ref { suggestion := s!"(copy {nm})" } (origSpan? := some (synth off[i]! off[i + nm.length]!)) (header := s!"hpl[{d.id.text}]:")
          (codeActionPrefix? := s!"leaner: copy `{nm}` at line {(← getFileMap).toPosition ⟨off[i]!⟩ |>.line}: ")
        n := n + 1
    | .attribute .. | .text _ | .remove .. => pure ()
  return n

end Hpl.EditorHints
