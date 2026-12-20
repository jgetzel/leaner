module

public import Hpl.Front.RepLoops
public import Hpl.Front.Boundary
public import Hpl.Front.Rep
public import Hpl.Front.Layout.Of
import Hpl.Front.Import.Layout
open Gear

public section

namespace Hpl.RepReport

open Std (HashMap)

def keyShow (t : Place.TL) : String := t.key.render

def decidedOf (t : Place.TL) : Ty := t.want.getD t.lay

structure Row where
  kind : String
  decl : String
  site : String
  ty : String
  found : String
  expected : String
  cause : String
  stale : String := "-"

def Row.line (r : Row) : String :=
  "ty-rep\t" ++ "\t".intercalate [r.kind, r.decl, r.site, r.ty, r.found, r.expected, r.cause, r.stale]

open Rep (Env)

def hasFixed (adts : HashMap Ty.Key AdtInfo) (t : Ty) : Bool :=
  Ty.any adts { arr := true, adt := true, sum := true } (fun u => u.fixed?.isSome) t

abbrev Ix := Rep.Index

def Ix.rep? (ix : Ix) (k : Ty.Lean) : Option Ty :=
  match ix.lookup k with
  | .layout t => some t
  | .lean => some (Rep.leanOf k)
  | .undecided | .missing | .conflict => none

def Ix.cls (ix : Ix) (later : Bool) (t : Place.TL) (cause : Option String := none) : String :=
  if let some issue := t.key.binderIssue? then issue
  else if t.key.hasVar then "open"
  else match ix.lookup t.key with
    | .missing => "untabled"
    | .undecided => "undecided"
    | .conflict => "conflict"
    | .lean => if t.thint.isSome then "thint" else if t.want.isNone then "lean" else cause.getD (if later then "edited" else "mismatch")
    | .layout w =>
      if t.thint.isSome then "thint"
      else if Ty.sameRep (decidedOf t) w then "ok"
      else cause.getD (if later then "edited" else "mismatch")

def storage (e : Env) (d : Decl) : HashMap Var String :=
  d.body.fold (fun m a => match a with
    | .let x _ _ rhs _ =>
      if (Expr.conv? rhs).isSome then m.insert x "conversion"
      else match rhs with
        | .prim f _ | .call f _ =>
          if e.resultSite f matches some .constRead then m.insert x "constRead" else m
        | _ => catchall% m
    | _ => catchall% m) {}

abbrev Adts := HashMap Ty.Key AdtInfo

def ownerRows (active : List AdtInfo) (expected : Adts) : List Row :=
  active.filterMap fun a => do
    let b ← expected[a.name]?
    guard (!a.identical b)
    return { kind := "repOwner", decl := "p0", site := "import", ty := a.name.render,
             found := (repr a).pretty 1000000, expected := (repr b).pretty 1000000, cause := "active record differs from rep" }

def refs (t : Ty) : List Ty.Key :=
  Ty.fold {} { adt := false, sum := false } (fun ks u => match u with
    | .adt k | .sum k => k :: ks
    | _ => catchall% ks) [] t

def recordIssue? (a b : Adts) (root : Ty) : Option (String × String) := Id.run do
  let mut seen : Std.HashSet Ty.Key := {}
  let mut todo := refs root
  for _ in [0:a.size + 1] do
    let some k := todo.find? (!seen.contains ·) | return none
    let some x := a[k]? | return some (if b.contains k then "repOrder" else "repIncomplete", s!"missing forward record {k.render}")
    let some y := b[k]? | return some ("repOrder", s!"missing reverse record {k.render}")
    unless x.identical y do return some ("repOrder", s!"changed record {k.render}")
    seen := seen.insert k
    todo := x.fieldTys.flatMap refs ++ todo.filter (!seen.contains ·)
  return some ("repIncomplete", "incomplete traversal")

abbrev Decision := Option (Option Ty) × Adts

def orderRows (ks : List Ty.Lean) (forward backward : HashMap Ty.Lean Decision) : List Row :=
  let render : Option (Option Ty) → String
    | none => "unavailable"
    | some none => "lean"
    | some (some t) => t.show
  let issues := ks.filterMap fun k => Id.run do
    let (left, a) := forward.getD k (none, {})
    let (right, b) := backward.getD k (none, {})
    let row (kind why : String) : Row :=
      { kind, decl := "p0", site := "replay", ty := k.render, found := render left, expected := render right, cause := why }
    unless k.closed do return some (row "repIncomplete" "open key")
    match left, right with
    | none, _ | _, none => return some (row "repIncomplete" "unavailable decision")
    | some none, some none => return none
    | some (some x), some (some y) =>
      unless x.sameStorage y do return some (row "repOrder" "changed layout")
      return (recordIssue? a b x).map fun (kind, why) => row kind why
    | _, _ => return some (row "repOrder" "changed placement")
  { kind := "repReplay", decl := "p0", site := s!"keys={ks.length}", ty := "-", found := "-", expected := "-",
    cause := s!"issues={issues.length}" } :: issues

def replayRows (cx : Hpl.Layout.Ctx) (p : Program) : List Row :=
  let keys := p.types.map (·.key)
  let run (ks : List Ty.Lean) := Id.run do
    let mut state : Import.Layout.State := {}
    let mut rows : HashMap Ty.Lean Decision := {}
    for k in ks do
      let (r, next) := Import.Layout.repIn cx state k
      if r.isOk then state := next
      rows := rows.insert k (r.toOption, state.adts)
    return (rows, state.adts)
  let (forward, adts) := run keys
  orderRows keys forward (run keys.reverse).1 ++ ownerRows p.adts adts

def detailRows (ix : Ix) (stage : String) (later : Bool) (p : Program) : List Row :=
  let e := Env.of p
  p.decls.flatMap fun d =>
    let kinds := storage e d
    let defs := HashMap.ofList (Rep.letsOf d)
    let detail (x : Option Var) (t : Place.TL) : Option Row := do
      let c := ix.cls later t (x.bind (kinds[·]?))
      guard (c == "lossy" || c == "open" || c == "mismatch" || c == "undecided" || c == "conflict" || c == "untabled")
      let site := (x.map fun y => s!"x_{y}").getD "ret"
      let origin := match x.bind (defs[·]?) with
        | some (.proj s _) => s!"projection {repr s}"
        | some (.prim f _) => s!"primitive {f}"
        | some (.op (.clo o@(.call _)) _) => s!"primitive {o.ext.name}"
        | some (.call f _) => s!"call {f}"
        | some (.ctor c ..) => s!"constructor {c}"
        | some _ => catchall% "local"
        | none => if x.isNone then "result" else if d.params.any (some ·.1 == x) then "parameter" else "join"
      return { kind := "repBinder", decl := toString d.name, site, ty := keyShow t, found := (decidedOf t).show,
               expected := ((ix.rep? t.key).map Ty.show).getD "-", cause := s!"stage={stage};class={c};origin={origin};lay={t.lay.show}" }
    (detail none d.ret).toList ++ (d.params ++ d.body.binders).filterMap fun (x, t) => detail x t

def repRows (ix : Ix) (p : Program) : List Row :=
  let e := Env.of p
  let rows := p.decls.foldl (init := ([] : List Row)) fun rows d =>
    let kinds := storage e d
    let bs : List (String × Option String × Place.TL) := (d.params.map fun (x, t) => (s!"param x_{x}", none, t)) ++ [("ret", none, d.ret)] ++
      (d.body.binders.map fun (x, t) => (s!"x_{x}", kinds[x]?, t))
    bs.foldl (init := rows) fun rows (site, origin, t) =>
      match ix.rep? t.key with
      | some w =>
        let found := t.lay
        if Ty.sameRep found w then rows
        else { kind := "repMismatch", decl := toString d.name, site, ty := keyShow t, found := found.show, expected := w.show,
               cause := origin.getD (if hasFixed e.adts found != hasFixed e.adts w then "refinement" else if found == .obj then "lean-layout-for-hpl-decided" else if w == .obj then "hpl-layout-for-lean-decided" else "other-layout") ++ ";exp=rep" } :: rows
      | none => rows
  rows.reverse

def moduleCount (ix : Ix) (p : Program) : Nat :=
  let e := Env.of p
  p.decls.foldl (init := 0) fun n d =>
    let tl : HashMap Var Place.TL := d.foldBinders (fun m x t => m.insert x t) {}
    d.body.collect (fun
      | .let _ _ _ (.call f xs) _ => match ((e.exts[f]?).map (·.kind) : Option ExtKind) with
        | some (.hpl _ ps _) => (xs.zip ps).filterMap fun (a, l) => (tl[a.var]?).bind fun t => (ix.rep? t.key).bind fun w => if Ty.sameRep l w then none else some ()
        | _ => catchall% []
      | _ => catchall% []) |>.length |> (n + ·)

def classRows (ix : Ix) (stage : String) (later : Bool) (p : Program) : List Row :=
  let e := Env.of p
  let m : HashMap String Nat := p.decls.foldl (init := {}) fun m d =>
    let kinds := storage e d
    let count (m : HashMap String Nat) (c : String) := m.insert c (m.getD c 0 + 1)
    d.foldBinders (fun m x t => count m (ix.cls later t kinds[x]?)) (count m (ix.cls later d.ret))
  let m := if later then m else m.insert "module" (moduleCount ix p)
  (m.toList.mergeSort (·.1 ≤ ·.1)).map fun (c, n) =>
    { kind := "repClass", decl := stage, site := s!"binders={n}", ty := c, found := "-", expected := "-", cause := "-" }

def keyRows (stage : String) (p : Program) : List Row :=
  let (n, lossy, opn) := p.decls.foldl (init := (0, 0, 0)) fun acc d =>
    ((d.params ++ d.body.binders).map (·.2) ++ [d.ret]).foldl (init := acc) fun (n, l, o) t =>
      (n + 1, l + (if t.key.binderIssue?.isSome then 1 else 0), o + (if t.key.hasVar then 1 else 0))
  let convs := p.decls.flatMap fun d =>
    let keys : Std.HashMap Var Ty.Lean := (d.params ++ d.body.binders).foldl (fun m (x, t) => m.insert x t.key) {}
    d.body.collect fun
      | .let x (t : Place.TL) _ (.conv c y) _ => [(d.name, x, y.var, c.kind t.key, keys.getD y.var .anyTy, t.key)]
      | _ => catchall% []
  let isNat (k : Ty.Lean) := k.unbounded == .natTy
  let natOff (c : Conv.Kind) (s r : Ty.Lean) := match c with
    | .natSmall => !isNat s
    | .natBox => !isNat r
    | .unbox => isNat s
    | .box => isNat r
    | .rebox | .retag | .reshape => false
  let erased := (convs.filter fun (_, _, _, _, _, k) => k.unbounded == .anyTy).length
  let nat := (convs.filter fun (_, _, _, c, s, r) => natOff c s r).length
  let anyScalar := p.decls.flatMap fun d =>
    (((d.params ++ d.body.binders).map fun (x, t) => (s!"x_{x}", t)) ++ [("ret", d.ret)]).filterMap fun (x, t) =>
      if t.key.unbounded == .anyTy && t.ty matches .scalar then some { kind := "repAnyScalar", decl := toString d.name, site := x, ty := reprStr t.lay, found := "-", expected := "-", cause := s!"stage={stage}" } else none
  let cloneAny := p.decls.flatMap fun d => if d.made.isEmpty then [] else
    (((d.params.map fun (x, t) => (s!"x_{x}", t)) ++ [("ret", d.ret)] : List (String × Place.TL))).filterMap fun (x, t) =>
      if t.key.anyHead then some { kind := "repCloneAny", decl := toString d.name, site := x, ty := t.key.render, found := "-", expected := "-", cause := s!"stage={stage}" } else none
  let detail := anyScalar ++ cloneAny ++ convs.filterMap fun (f, x, y, c, s, k) =>
    if k.unbounded == .anyTy || natOff c s k then some { kind := "repConvKey", decl := toString f, site := s!"x_{x}", ty := k.render, found := s!"x_{y}:{s.render}", expected := reprStr c, cause := s!"stage={stage}" } else none
  [{ kind := "repKeys", decl := stage, site := s!"binders={n}", ty := s!"lossy={lossy}", found := "-", expected := s!"open={opn}", cause := s!"convErased={erased};natConvOff={nat};anyScalar={anyScalar.length};cloneAny={cloneAny.length}" }] ++ (if stage == "final" then detail else [])

def madeTags (d : Decl) : List String := d.made.reverse.map (·.2.tag)

def variantSig (d : Decl) : HashMap String (Array (Ty × String)) :=
  let ps := d.params.zipIdx.map fun ((_, t), i) => (t, s!"p{i}")
  (ps ++ [(d.ret, "ret")]).foldl (fun m (t, pos) => m.insert (keyShow t) ((m.getD (keyShow t) #[]).push (t.lay, pos))) {}

def sigLayouts (a : Array (Ty × String)) : List Ty := a.toList.map (·.1) |>.eraseDups

def variantRows (p : Program) : List Row :=
  let ev := Env.of p
  let adts := ev.adts
  let groups : HashMap Lean.Name (Array Decl) := p.decls.foldl (init := {}) fun m d =>
    let b := d.origin
    if b.isAnonymous || ev.visible.contains d.name then m else m.insert b ((m.getD b #[]).push d)
  groups.toList.flatMap fun (b, vs) =>
    if vs.size < 2 then [] else
    let sigs := vs.map fun d => (d, variantSig d)
    let keys : List String := (sigs.toList.flatMap fun (_, m) => m.toList.map (·.1)).eraseDups
    keys.flatMap fun k =>
      let present := sigs.toList.filterMap fun (d, m) => (m[k]?).map (d, ·)
      match present with
      | [] | [_] => []
      | (d0, a0) :: rest =>
        rest.filterMap fun (d, a) =>
          let l0 := sigLayouts a0
          let l1 := sigLayouts a
          if l0.length == l1.length && l0.all l1.contains then none
          else some { kind := "variantRep", decl := toString b, site := s!"{(madeTags d0)}:{" ".intercalate (a0.toList.map (·.2))} vs {madeTags d}:{" ".intercalate (a.toList.map (·.2))}",
                      ty := (keys.find? (· == k)).getD k, found := " | ".intercalate (l1.map Ty.show), expected := " | ".intercalate (l0.map Ty.show),
                      cause := (if l0.any (hasFixed adts) != l1.any (hasFixed adts) then "refinement" else "rep") ++ s!";{d0.name} vs {d.name}" }

def polyParam (e : Env) (f : Lean.Name) (i : Nat) : Bool :=
  match e.decls[f]? with
  | some g => match g.params[i]? with
    | some (_, t) => t.key == .anyTy || t.key == .erasedTy || (t.key matches .var _)
    | none => false
  | none => false

def edgeText : Conversion.Edge → String
  | .arg f i => s!"{f}.arg[{i}]"
  | .result f => s!"{f}.result"
  | .param i => s!"param[{i}]"
  | .capture f i => s!"{f}.capture[{i}]"
  | .field c s => s!"ctor[{c}].{repr s}"
  | .component i => s!"component[{i}]"
  | .element i => s!"element[{i}]"
  | .operation o i => s!"{repr o}.arg[{i}]"
  | .applyFn => "apply.fn"
  | .applyArg i => s!"apply.arg[{i}]"
  | .applyResult => "apply.result"
  | .join j i => s!"join[{j}].arg[{i}]"
  | .ret => "return"
  | .scrut => "scrutinee"
  | .localValue => "local"

def siteText : Boundary.Site → String
  | .leanParam => "leanParam"
  | .leanResult => "leanResult"
  | .externParam _ isErased poly => if isErased then "externErased" else if poly then "externPoly" else "externParam"
  | .externResult poly => if poly then "externPolyResult" else "externResult"
  | .callback => "callback"
  | .papArg typed => if typed then "typedCapture" else "papArg"
  | .apArg => "apply"
  | .cffiArg _ => "cffiArg"
  | .taskPayload => "taskPayload"
  | .cloLeanEntry captured => if captured then "closureCapture" else "closureEntry"
  | .constRead => "constRead"
  | .erased => "erased"

def portText (p : Rep.Port) : String :=
  let binder := (p.binder.map fun x => s!"x_{x}.").getD ""
  let arg := (p.index.map fun i => s!"#{i}").getD ""
  let read := (p.read.map fun r => s!"({repr r})").getD ""
  binder ++ edgeText p.edge ++ arg ++ read

def costText : Rep.Cost → String
  | .walk => "walk"
  | .bounded => "bounded"
  | .build => "build"
  | .unknown => "unknown"

def endText (t : Conversion.End) : String := s!"{t.key.render}@{t.lay.show}[{repr t.lay.place}]"

def blockText : Rep.Block → String
  | (f, j) => (j.map fun i => s!"{f}.join[{i}]").getD (toString f)

def loopSetRows (stage : String) (sets : Rep.LoopSets) (used : List Nat) : List Row :=
  let need := ((Graph.reach sets.parents used).toArray.qsort (· < ·)).toList
  need.filterMap fun i => sets.sets[i]?.map fun (cycle, ps) =>
    { kind := "loopSet", decl := stage, site := s!"set={i}", ty := "-",
      found := if cycle.isEmpty then "-" else ",".intercalate (cycle.map blockText),
      expected := if ps.isEmpty then "-" else ",".intercalate (ps.map toString),
      cause := s!"stage={stage};cycle={cycle.length};parents={ps.length}" }

def conversionRows (stage : String) (p : Program) : List Row :=
  let e := Env.of p
  let sets := Rep.loopSets p
  let lens : Array (Thunk Nat) := sets.sets.mapIdx fun i _ => Thunk.mk fun _ => (sets.members i).length
  let tagged := p.decls.flatMap fun d =>
    let g := Rep.edges e d
    d.body.collect fun
      | .let x t _ a _ =>
        let row (kind cause : String) (c : Conversion) : Row :=
          { kind, decl := toString d.name, site := s!"x_{x}", ty := c.dst.key.render, found := endText c.src,
            expected := endText c.dst, cause := s!"stage={stage};op={repr c.op};request={edgeText c.edge};{cause}" }
        match Rep.event? e g x t a with
        | none => []
        | some event =>
          let c := event.plan
          let src := (event.origin.map portText).getD "composite"
          let planned := match a with
            | .conv k _ => k.planned
            | _ => catchall% false
          let via := if planned && !event.stale then "plan" else "expr"
          let info := s!"class={costText event.cost};src={src};via={via}"
          let invalid := event.invalid.map fun err => row "convInvalid" s!"{info};issue={repr err}" c
          let changed := if event.stale then [row "convChanged" info c] else []
          let read := if c.op == .unbox && event.origin.any (·.read.isSome) then [row "leanRead" info c] else []
          let set := if event.cost != .walk then none else sets.setOf[(d.name, x)]?
          let n := (set.bind fun i => (lens[i]?).map (·.get)).getD 0
          let live := match a with
            | .conv k y => Rep.nodeSites g x k y.var
            | _ => catchall% event.sites
          let edgeLive := match a with
            | .conv k _ => k.edge.any fun e => match k.src == .obj, k.dst == .obj with
              | false, true => event.uses.any (·.edge == e)
              | true, false => (Rep.requiring (event.origin.bind (·.site))).isSome
              | true, true | false, false => false
            | _ => catchall% false
          let sites := if event.sites.isEmpty then [none] else event.sites.map some
          let uses := sites.flatMap fun site =>
            let label := (site.map siteText).getD "internal"
            let cause := s!"{info};site={label}"
            let stale := match site with
              | some s => if live.contains s || edgeLive then "live" else "stale"
              | none => "-"
            let kind := if event.cost != .walk then "convSite" else if site.isSome then "walkAtSite" else "walkOffSite"
            ({ row kind cause c with stale }, none) :: (set.map fun i => ({ row "loopCount" s!"{cause};loopSet={i};n={n}" c with stale }, some i)).toList
          (invalid ++ changed ++ read).map (·, none) ++ uses
      | _ => catchall% []
  tagged.map (·.1) ++ loopSetRows stage sets (tagged.filterMap (·.2))

def staleRow (stage : String) (rows : List Row) : Row :=
  let n := (rows.filter fun r => r.stale == "stale" && r.kind != "loopCount").length
  { kind := "convStale", decl := stage, site := "-", ty := "-", found := "-", expected := "-", cause := s!"stage={stage};n={n}" }

def conversionReport (stage : String) (p : Program) : List Row :=
  let rows := conversionRows stage p
  rows ++ [staleRow stage rows]

def erasedRows (ix : Ix) (p : Program) : List Row :=
  let e := Env.of p
  p.decls.flatMap fun d =>
    let tl : HashMap Var Place.TL := (d.params ++ d.body.binders).foldl (fun m (x, t) => m.insert x t) {}
    d.body.collect fun
      | .let x _ _ (.call f xs) _ =>
        xs.zipIdx.filterMap fun (a, i) =>
          match tl[a.var]? with
          | some t => match ix.rep? t.key with
            | some w => if polyParam e f i && w != .obj then some { kind := "erasedSite", decl := toString d.name, site := s!"x_{x} arg{i}", ty := keyShow t, found := t.lay.show, expected := w.show, cause := s!"call {f}" } else none
            | none => none
          | none => none
      | .let x _ _ (.ap _ xs) _ =>
        xs.zipIdx.filterMap fun (a, i) =>
          match tl[a.var]? with
          | some t => match ix.rep? t.key with
            | some w => if w != .obj then some { kind := "erasedSite", decl := toString d.name, site := s!"x_{x} arg{i}", ty := keyShow t, found := t.lay.show, expected := w.show, cause := "closure call" } else none
            | none => none
          | none => none
      | _ => catchall% []

def anyKey (k : Ty.Lean) : Bool := k == .const ``lcAny

partial def compat (a b : Ty.Lean) : Bool :=
  anyKey a || anyKey b || match a, b with
    | .app h us as, .app h' us' bs => h == h' && us == us' && as.length == bs.length && (as.zip bs).all fun (x, y) => compat x y
    | .arrow d c, .arrow d' c' => compat d d' && compat c c'
    | .mdata s t, .mdata s' t' => s == s' && compat t t'
    | .sized n t, .sized n' t' | .bounded n t, .bounded n' t' => n == n' && compat t t'
    | _, _ => a == b

def fieldClass (D : Ty.Datas) (ky : Ty.Lean) (c : Option Nat) (kx : Ty.Lean) (sl : Slot) : String :=
  match D.keyAt ky c sl with
  | some k => if k == kx then "same" else if compat k kx then "refined" else "differs"
  | none => if (D.ctors? ky).isSome then (if c.isNone then "ambiguous" else "noSlot") else "untabled"

partial def projsIn (tl : HashMap Var Place.TL) (K : List (Var × Nat)) : Code → List (Var × Ty.Lean × Option Nat × Ty.Lean × Slot)
  | .let x t _ e k =>
    let here := match e with
      | .proj sl y => match tl[y.var]? with
        | some u => [(x, u.key, K.lookup y.var, t.key, sl)]
        | none => []
      | _ => catchall% []
    here ++ projsIn tl K k
  | .jp _ _ _ b k => projsIn tl K b ++ projsIn tl K k
  | .cases x alts d => alts.flatMap (fun (c, b) => projsIn tl ((x.var, c) :: K) b) ++ ((d.map (projsIn tl K)).getD [])
  | .inc _ _ k | .dec _ k => projsIn tl K k
  | .jmp .. | .ret _ | .unreachable => []

def fieldRows (p : Program) : List Row :=
  let D := p.datas
  let projs := p.decls.flatMap fun d =>
    let tl : HashMap Var Place.TL := (d.params ++ d.body.binders).foldl (fun m (x, t) => m.insert x t) {}
    (projsIn tl [] d.body).map fun (x, ky, c, kx, sl) => (s!"{d.name} x_{x}", ky, c, kx, sl)
  let m : HashMap String Nat := projs.foldl (fun m (_, ky, c, kx, sl) => let k := fieldClass D ky c kx sl; m.insert k (m.getD k 0 + 1)) {}
  let counts := (m.toList.mergeSort (·.1 ≤ ·.1)).map fun (k, n) =>
    { kind := "fieldKey", decl := "p0", site := s!"projs={n}", ty := k, found := "-", expected := "-", cause := "-" }
  let bad (k : String) : Bool := k == "differs" || k == "noSlot" || k == "ambiguous"
  let misses := (projs.filter fun (_, ky, c, kx, sl) => bad (fieldClass D ky c kx sl)).take 40 |>.map fun (site, ky, c, kx, sl) =>
    { kind := "fieldKeyMiss", decl := "p0", site, ty := ky.render, found := kx.render, expected := ((D.keyAt ky c sl).map (·.render)).getD "-",
      cause := fieldClass D ky c kx sl ++ s!";ctor={c};slot={repr sl}" }
  counts ++ misses

def report (p0 p : Program) : List Row :=
  let ix := p0.repIndex
  fieldRows p0 ++ classRows ix "p0" false p0 ++ classRows ix "final" true p ++ keyRows "p0" p0 ++ keyRows "final" p ++
    detailRows ix "p0" false p0 ++ detailRows ix "final" true p ++ repRows ix p ++ variantRows p ++
    conversionReport "p0" p0 ++ conversionReport "final" p ++ erasedRows ix p

end Hpl.RepReport
