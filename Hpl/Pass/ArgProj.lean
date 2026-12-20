module

import Gear.Fix
public import Hpl.Pass.PassM
public import Hpl.Pass.Fields
import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Hpl.Pass.Inline
import Hpl.Front.Par
open Gear

public section

namespace Hpl.ArgProj

open Std (HashMap HashSet)

def fits (d : Decl) (calls : List (List Operand)) (uses : HashMap Var (List Fields.Use)) (cased : HashSet Var) (p : Var) (i : Nat) : Bool :=
  !cased.contains p && calls.all (fun xs => (xs[i]?.map (·.var)) == some p) &&
    (uses.getD p []).all (Fields.Use.ok true (fun g j => g == d.name && j == i) (fun _ _ => false) false (fun _ => true))

private def candidates (p : Program) : HashSet Lean.Name :=
  let (called, possible) := p.decls.foldl (fun (called, possible) d =>
    let (called, hasSite) := d.body.fold (fun (called, hasSite) c => match c with
      | .let _ _ _ (.proj ..) _ => (called, true)
      | .let _ _ _ (.call g _) _ => (called.insert g, hasSite || g == d.name)
      | _ => catchall% (called, hasSite)) (called, false)
    (called, if hasSite then possible.insert d.name else possible))
    (({} : HashSet Lean.Name), ({} : HashSet Lean.Name))
  called ∩ possible

def kept (inl : HashMap Lean.Name Decl) (called : HashSet Lean.Name) (d : Decl) : Bool :=
  called.contains d.name && !inl.contains d.name && (Par.kind? d).all (· == .join)

private def fullScalarRecord (t : Place.TL) (fs : Fields.Reads) : Bool :=
  match t.want with
  | some (.struct _ r) =>
    fs.length > 1 && fs.length == r.fields.length &&
      r.fields.all fun (s, ty) => ty.isScalar && fs.any fun (k, _, u) => k.sameAt s && u.lay == ty
  | _ => false

def copy? (D : Ty.Datas) (modes : Bool) (keep : Decl → Bool) (d : Decl) : Option (Decl × List (Nat × List Fields.Want) × Fields.FieldMap) :=
  if modes && d.moded || d.noAlloc || d.nonblocking || d.once || d.cinline || !keep d then none else
  let ranges := d.ranges
  if !d.params.any (fun (x, t) => t.lay == .obj && !ranges.contains x) then none else
  let ix := Fields.Index.of d.body (projOnly := true) (params := some d.params)
  let calls := ix.callsRev.filterMap fun (g, xs) => if g == d.name then some xs else none
  let recursive := !calls.isEmpty
  let sel : List (Decl.Param × Option (List (Slot × Var × Place.TL))) := d.formals.zipIdx.map fun (a, i) =>
    let (p, t) := a.binder
    if t.lay != .obj || ranges.contains p || !fits d calls ix.uses ix.cased p i || (!recursive && d.ret.want.isSome && t.want == d.ret.want) then (a, none) else
    let fs : Fields.Reads := (ix.readsRev.getD p []).foldr (fun (s, y, u) acc =>
      if !ix.uses.contains y || acc.any (·.1 == s) then acc else
      let key := u.key.refineRead (D.keyAt t.key none s (t.hint.getD t.lay))
      (s, y, (u.withKey key).withObject none) :: acc) []
    let project := if recursive then !fullScalarRecord t fs else !fs.isEmpty
    (a, if project then some fs.reverse else none)
  if sel.all (·.2.isNone) then none else
  let fresh (p : Var) : Bool := ix.hints[p]? matches some (.struct ..)
  let formals := sel.flatMap fun (p, fs) => match fs with
    | some fs => fs.map fun (_, x, tl) => { x, tl, borrowed := p.borrowed && tl.lay == .obj, lent := p.lent && tl.lay == .obj }
    | none => [p]
  let pos := sel.zipIdx.filterMap fun ((p, fs), i) => fs.map fun fs => (i, fs.map fun (s, _, yt) => ({ slot := s, read := yt, fresh := fresh p.x, held := recursive } : Fields.Want))
  let fields : Fields.FieldMap := sel.foldl (init := {}) fun m (p, fs) => match fs with
    | some fs => m.insert p.x (fs.map fun (s, y, _) => (s, y, none))
    | none => m
  some ({ d with
    name := Made.argProj.name d.name, made := (d.name, .argProj) :: d.made, formals, internal := true }, pos, fields)

def makeCopies (modes : Bool) (keep : Decl → Bool) (p : Program) (ds : List Decl) : List (Lean.Name × Decl × List (Nat × List Fields.Want) × Fields.FieldMap) :=
  (Fresh.named (Fresh.used p) ds (copy? p.datas modes keep) fun d c (pos, fields) => (d.name, c, pos, fields)).1

def rewrite (cps : Copies) (kept : Bool) (fields : Fields.FieldMap) (d : Decl) : Decl × Array Event :=
  if kept && fields.isEmpty && !d.body.any (fun | .let _ _ _ (.call g _) _ => cps.contains g | _ => false) then (d, #[]) else
  let own := match cps[d.name]? with
    | some (c, pos) => cps.insert d.name (c, pos.map fun (i, ws) => (i, ws.map ({ · with held := false })))
    | none => cps
  let (body, st) := (Fields.rw { calls := own } { fields } d.body).run { next := Decl.firstVar d }
  ({ d with body }, st.sites.filterMap fun (x, g, r) => match r, cps[g]? with
    | some n, some (cp, _) => some (.projected d.name x g cp n)
    | none, _ => if kept && g != d.name then some (.fieldUnread d.name x g) else none
    | _, none => none)

def prune (copies : HashSet Lean.Name) (ds : List Decl) : List Decl :=
  let callers : HashMap Lean.Name (List Lean.Name) := ds.foldl (fun m d => d.body.callees.foldl (fun m g => if g == d.name then m else m.insert g (d.name :: m.getD g [])) m) {}
  let parallel : HashSet Lean.Name := ds.foldl (fun s d => if (Par.kind? d).isSome then s.insert d.name else s) {}
  let live := Fix.gfp (ds.filterMap fun d => if copies.contains d.name then some d.name else none) fun s g =>
    parallel.contains g || (callers.getD g []).any fun f => !copies.contains f || s.contains f
  ds.filter fun d => !copies.contains d.name || live.contains d.name

def settle (made : List (Lean.Name × Decl × List (Nat × List Fields.Want) × Fields.FieldMap)) (cps : Copies) (ds : List Decl) : List Decl × Copies :=
  let decls := prune (made.foldl (fun s (_, c, _, _) => s.insert c.name) {}) ds
  let live : HashSet Lean.Name := decls.foldl (·.insert ·.name) {}
  (decls, cps.filter fun _ (c, _) => live.contains c)

def programC (modes : Bool) (p : Program) (noinline : Lean.Name → Bool) : Program × Copies × Array Event :=
  let inl := Inline.candidates p noinline
  let called := candidates p
  let made := makeCopies modes (kept inl called) p p.decls
  if made.isEmpty then (p, {}, #[]) else
  let cps : Copies := made.foldl (fun m (f, c, pos, _) => m.insert f (c.name, pos)) {}
  let work : List (Decl × Fields.FieldMap) := p.decls.map (·, {}) ++ made.map fun (_, c, _, fields) => (c, fields)
  let rs := work.map fun (d, fields) => rewrite cps true fields d
  let (decls, cps) := settle made cps (rs.map (·.1))
  (p.withDecls decls, cps, rs.foldl (fun l r => l ++ r.2) #[])

def program (modes : Bool) (p : Program) (noinline : Lean.Name → Bool) : Program × Array Event := let (q, _, log) := programC modes p noinline; (q, log)

private structure Late where
  p : Program
  cps : Copies
  tried : HashSet Lean.Name
  log : Array Event
  first : Bool

private def Late.untried (s : Late) : List Decl :=
  let copies : HashSet Lean.Name := s.cps.fold (fun m _ (c, _) => m.insert c) {}
  s.p.decls.filter fun d => !s.tried.contains d.name && !copies.contains d.name

private def Late.measure (s : Late) : Nat := s.untried.length + (if s.first then 1 else 0)

private def lateRound (modes : Bool) (s : Late) : Late :=
  let made := makeCopies modes (kept {} (candidates s.p)) s.p s.untried
  if !s.first && made.isEmpty then s else
  let cps : Copies := made.foldl (fun m (f, c, pos, _) => m.insert f (c.name, pos)) s.cps
  let work : List (Decl × Fields.FieldMap) := s.p.decls.map (·, {}) ++ made.map fun (_, c, _, fields) => (c, fields)
  let rs := work.map fun (d, fields) => rewrite cps false fields d
  let (decls, cps) := settle made cps (rs.map (·.1))
  { p := s.p.withDecls decls, cps, tried := made.foldl (fun t (f, _, _, _) => t.insert f) s.tried,
    log := s.log ++ rs.foldl (fun l r => l ++ r.2) #[], first := false }

def programLate (modes : Bool) (cps : Copies) (p : Program) : Program × Array Event :=
  let ar : HashMap Lean.Name Nat := p.decls.foldl (fun m d => m.insert d.name d.formals.length) {}
  let cps : Copies := cps.fold (fun m f (c, pos) =>
    match ar[f]?, ar[c]? with
    | some n, some n' => if n' + pos.length == n + (pos.map (·.2.length)).sum then m.insert f (c, pos) else m
    | _, _ => m) {}
  let s := Fix.shrink Late.measure (lateRound modes) { p, cps, tried := cps.fold (fun t f _ => t.insert f) {}, log := #[], first := true }
  (s.p, s.log)

end Hpl.ArgProj

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def argproj : Pass Unit ArgProj.Copies {} {} where
  name := "argproj"
  Params := PassCache.Facts.Index × Gates
  params c _ := (c.facts.index, gates [.unique] c)
  enabled c := !c.flags.off .argproj
  finish := .snapS
  run := fun (ix, g) _ p => do
    let (q, acps, log) := ArgProj.programC (!g.off .unique) p (ix.forDecls p.decls).noinline
    events (.argproj log)
    return (.out q, acps)

def argprojLate : Pass ArgProj.Copies Unit {} {} where
  name := "argproj-late"
  label := "argproj"
  Params := Gates
  params c _ := gates [.unique] c
  enabled c := !c.flags.off .argproj
  finish := .snapS
  run g cps p := do return (.out (← reported .argproj (ArgProj.programLate (!g.off .unique) cps p)), ())

end Hpl.Pipeline.Passes
