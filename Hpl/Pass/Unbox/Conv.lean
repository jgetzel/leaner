module

public import Hpl.Pass.PassTypes
public import Hpl.Front.IRUtil
public import Hpl.Front.CodeKit
import Hpl.Spec.Layout
import Gear.Graph
import Hpl.Front.Rep
import Hpl.Pass.LayoutEnv
open Gear

public section

namespace Hpl.Unbox

open Std

def err (msg : String) : M α := do throw (.cannot (← read).decl msg false)

def bug (msg : String) : M α := do throw (.cannot (← read).decl msg true)

def ren (x : Var) : M Var := return ((← get).ren.getD x (.of x)).var

def tyOf (x : Var) : M Ty := do
  match (← get).tys[x]? with
  | some t => return t
  | none => bug s!"unbound variable x_{x} in the unboxing pass"

def setTy (x : Var) (t : Ty) (e : Option Expr := none) : M Unit :=
  modify fun s => { s with tys := s.tys.insert x t, defs := match e with
    | some e => s.defs.insert x e | none => s.defs }

def requireKey (where_ : Thunk String) : Option Ty.Lean → M Ty.Lean
  | none => do throw (.check s!"leaner: unbox: missing type key for {where_.get} in `{(← read).decl}`")
  | some k => pure k

def keyOf (y : Var) : M Ty.Lean := do requireKey s!"x_{y}" (← get).keys[y]?

def elemKey (k : Ty.Lean) : M Ty.Lean := requireKey s!"element of {k}" k.elem?

def fieldKey (lay : Ty) (k : Ty.Lean) (c i : Nat) : M Ty.Lean := do
  let cx ← read
  requireKey s!"field {i} of constructor {c} of {k}" (cx.datas.valueField? cx.adts lay k c i)

def slotKey (e : Hpl.Conversion.End) (c : Nat) (s : Slot) : M Ty.Lean := do
  requireKey s!"slot {repr s} of constructor {c} of {e.lay.fieldOwner e.key}" ((← read).datas.keyAt e.key (some c) s e.lay)

def emitTL (k : Ty.Lean) (t : Ty) : Expr → Place.TL
  | .lit (.nat _) | .lit (.str _) => if t.holds then { key := k, ty := .leaf, lay := t } else .stated k t
  | .conv c _ => if c.kind k == Conv.Kind.natBox && t.holds then { key := k, ty := .leaf, lay := t } else .stated k t
  | .pap .. => { key := k, ty := .closure, lay := t }
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit .erased | .lit (.boxed ..) | .lit (.static _) | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => .stated k t

def emit (k : Ty.Lean) (t : Ty) (e : Expr) (conv : Option Hpl.Conversion := none) : M Var := do
  let e := e.withPlan conv
  let k ← requireKey s!"{repr e}" (some k)
  let y ← fresh
  setTy y t e
  modify fun s => { s with pre := s.pre.push (y, emitTL k t e, e), keys := s.keys.insert y k }
  return y

def takePre : M (Array (Var × Place.TL × Expr)) := modifyGet fun s => (s.pre, { s with pre := #[] })

def withSrc (s : Option Src) (pre : Array (Var × Place.TL × Expr)) : Array (Var × Place.TL × Expr) :=
  pre.map fun q => (q.1, { q.2.1 with facts := { q.2.1.facts with src := s } }, q.2.2)

def adtInfo (n : Ty.Key) : M AdtInfo := do
  match (← read).adts[n]? with
  | some a => return a
  | none => bug s!"no layout for {n}"

def ctorFor (y : Var) (n : Ty.Key) : M Rec := do
  let a ← adtInfo n
  match (← get).ctorOf[y]?, a.ctors with
  | some i, cs => match cs.find? (·.cidx == i) with
    | some c => return c
    | none => bug s!"constructor {i} of {n}"
  | none, [c] => return c
  | none, _ => bug s!"projection out of {n} (x_{y}) outside a `cases` (matched: {(← get).ctorOf.toList})"

def projFits (s : Slot) (t : Ty) : Bool :=
  match s with
  | .obj _ => !(t matches .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .struct ..)
  | .usize _ => Ty.sameRep .usize t
  | .scalar _ _ st => Ty.sameRep st t

def flagged (a : Operand) (m : M Var) : M Operand := do
  let r ← ren a.var
  let n := (← get).pre.size
  let v ← m
  if let some c := a.cast then
    let keep (o : Operand) : Operand := if o.var == r && o.cast.isNone then { o with cast := some c } else o
    modify fun s => { s with pre := s.pre.extract 0 n ++ (s.pre.extract n s.pre.size).map fun (y, t, e) => (y, t, e.mapOps keep) }
  return { a with var := v }

def asTyFuel : Nat := 4096

def emitConversion (c : Hpl.Conversion) (e : Expr) : M Var :=
  emit c.dst.key c.dst.lay e c

def ctorMatch (adts : HashMap Ty.Key AdtInfo) (c : Nat) (hn wn : Ty.Key) : Option (List (Nat × Rec.Field)) := do
  let hc ← (← adts[hn]?).ctors.find? (·.cidx == c)
  let wc ← (← adts[wn]?).ctors.find? (·.cidx == c)
  guard (hc.fields.length == wc.fields.length)
  wc.placed.mapM fun wf => (hc.placed.findIdx? (·.lean == wf.lean)).map (·, wf)

def emitUnused (key : Ty.Lean) (t : Ty) : Nat → Unused → M Var
  | _, .lit l => emit key t (.lit l)
  | fuel + 1, .mk fs => do
    let .struct _ r := t | bug s!"unused struct of layout {t.show}"
    let vs ← fs.zipIdx.mapM fun ((ft, u), i) => do
      let fk ← fieldKey t key r.cidx i
      return Operand.of (← emitUnused fk ft fuel u)
    emit key t (.mk vs)
  | fuel + 1, .vmk c fs => do
    let vs ← fs.zipIdx.mapM fun ((ft, u), i) => do
      return Operand.of (← emitUnused (← fieldKey t key c i) ft fuel u)
    emit key t (.vmk c vs)
  | 0, .mk _ | 0, .vmk .. => bug s!"the unused value of a {t.show} nests deeper than {Ty.unusedFuel} layouts"

def Conv.litAt (word : Nat) (adts : HashMap Ty.Key AdtInfo) (want : Ty) : Placeholder → Option Unused
  | .nat n =>
    if want.isObj then some (.lit (.nat n)) else
    match want with
    | .bool => some (.lit (.bool (n != 0)))
    | .u8 | .u16 | .u32 | .u64 | .usize => some (.lit (.int want (want.wrapOn word n)) : Unused)
    | _ => catchall% Ty.unused adts Ty.unusedFuel want
  | .erased => if want.isObj then some (.lit .erased) else Ty.unused adts Ty.unusedFuel want
  | .ctor _ => Ty.unused adts Ty.unusedFuel want

def ofPlaceholder (y : Var) (key : Ty.Lean) (want : Ty) : M (Option Var) := do
  let adts := (← read).adts
  let fill (u : Option Unused) : M (Option Var) := do
    match u with
    | some u => return some (← emitUnused key want (Ty.unusedFuel + 1) u)
    | none => err s!"x_{y}, a value a Lean slot never reads, has no unused value at {want.show}"
  match (← get).defs[y]?.bind Placeholder.of? with
  | none => return none
  | some (.ctor c) =>
    match want with
    | .adt n =>
      if ((adts[n]?).bind fun a => a.ctors.find? (·.cidx == c)).any (·.fields.isEmpty) then return some (← emit key want (.ctor c 0 0 0 []))
      else fill (Ty.unused adts Ty.unusedFuel want)
    | .sum n =>
      if ((adts[n]?).bind (·.vals[c]?)) == some [] then return some (← emit key want (.vmk c []))
      else fill (Ty.unused adts Ty.unusedFuel want)
    | .struct .. | .arr _ => fill (Ty.unused adts Ty.unusedFuel want)
    | .obj | .int | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => return none
  | some p => fill (Conv.litAt (← read).word adts want p)

def originSiteOf (y : Var) : M (Option Boundary.Site) := do
  let cx ← read
  let st ← get
  if let some i := cx.params.findIdx? (· == y) then return cx.sites.sigSite cx.self (some i)
  match st.defs[y]? with
  | some (.call f _) => return cx.sites.callSite f none ((st.keys[y]?).map fun k => (.obj, k))
  | some (.prim f _) => return (cx.exts[f]?).bind Boundary.extResultSite
  | some (.op (.clo o) _) => return Boundary.cloResultSite o
  | some (.ap ..) => return some .apArg
  | some (.proj ..) | some (.field ..) | some (.vfield ..) => return st.fieldSites[y]?
  | some (.op (.arr op el) _) =>
    return if el == .obj && (op matches .get | .get! | .uget | .getBor | .getBor! | .ugetBor) then some .erased else none
  | _ => catchall% return none

def originSite (y : Var) : M (Option Boundary.Site) := do
  let s ← get
  if let some (.conv c _) := s.defs[y]? then return if c.slot then some .erased else none
  let k := s.keys[y]?
  return (← originSiteOf y).orElse fun _ => if k.any Ty.Lean.opaqueKey then some .erased else none

def useSite (site : Option Boundary.Site) (edge : Hpl.Conversion.Edge) (want : Ty) (key : Ty.Lean) : M (Option Boundary.Site) := do
  if site.isSome then return site
  let cx ← read
  match edge with
  | .arg f i =>
    if cx.sigs.contains f then return cx.sites.callSite (cx.workers.getD f f) (some i) (some (want, key))
    else return (cx.exts[f]?).bind (Boundary.extArgSite · i)
  | .capture f i =>
    match cx.sigs[f]? with
    | some (ps, _) => return some (if (cx.sites.entry f).any (i < ·) && ps[i]? == some .obj then .cloLeanEntry true else .papArg true)
    | none => return some (.papArg false)
  | .applyFn | .applyArg _ => return some .apArg
  | .ret | .result _ => return cx.sites.sigSite cx.self none
  | .param _ | .field .. | .component _ | .element _ | .operation .. | .applyResult | .join .. | .scrut | .localValue => return none

def inverse? (cx : Ctx) (s : St) (y : Var) (outer : Conv) (key : Ty.Lean) : Option Var := do
  let (inner, z) ← s.defs[y]?.bind Expr.conv?
  let src ← Layout.inverseSource? (Ty.sameBox cx.adts cx.shaped []) outer key inner (s.keys.getD y .anyTy) z
  guard (Layout.has s.tys src.var outer.dst)
  return src.var

def shapeOf (y : Var) (haveTy want : Ty) : M Conv.Shape := do
  match Conv.shape haveTy want with
  | .ok s => pure s
  | .error m => bug s!"{m} (x_{y}, bound by {repr ((← get).defs[y]?)})"

def emptyArr (x : Var) : M Bool := do
  let s ← get
  match s.defs[x]? with
  | some (.op (.arr .mkEmpty _) _) => pure true
  | some (.conv c y) =>
    match c.dst, s.defs[y.var]? with
    | .arr _, some (.op (.arr .mkEmpty _) [v]) => pure ((c.src matches .arr _) && Layout.has s.tys v.var .obj)
    | .arr _, some (.prim f xs) =>
      pure (c.src == .obj && (((← read).exts[f]?).any fun ext => ext.aop? == some .mkEmpty && xs.length == ext.params.length))
    | _, _ => catchall% pure false
  | _ => catchall% pure false

def slotEnd (shaped : Std.HashSet Ty.Key) (site : Option Boundary.Site) (t : Ty) : Bool :=
  site.any Boundary.Site.slot || Ty.leg shaped false t == .keep

private def convertAt (site : Option Boundary.Site) (y : Var) (hv want : Ty) (edge : Hpl.Conversion.Edge) (expected : Option Ty.Lean) : M Var := do
  let opq := expected.any Ty.Lean.opaqueKey
  let expected := expected.filter Ty.Lean.explicit
  if (← get).defs[y]? matches some (.op (.late .hole) []) then
    err s!"the late hole x_{y}, a {hv.show}, wanted as a {want.show} (Hpl.Late)"
  let src ← keyOf y
  let dst ← requireKey s!"target of x_{y} at {repr edge}" (expected.or (some src))
  if let some v ← ofPlaceholder y dst want then return v
  if (← get).defs[y]? matches some (.op (.lb .hole) []) && (want matches .obj | .adt _ | .sum _) then
    return ← emit dst want (.op (.lb .hole) [])
  let shape ← shapeOf y hv want
  let (site, held) ← match shape with
    | .unbox => do pure (← originSite y, some want)
    | .box => do
      let site := (← useSite site edge want dst).orElse fun _ => if opq then some .erased else none
      pure (site, some hv)
    | .same | .toFixedArr .. | .toFixedFixed .. | .ofFixed .. | .fields _ | .ofCtor .. | .sums .. | .viaLean => pure (none, none)
  let cx ← read
  let slot := held.any (slotEnd cx.shaped site)
  let node : Conv := { src := hv, dst := want, slot }
  if let some z := inverse? cx (← get) y node dst then return z
  let dk := if slot && (shape matches .box) then Ty.Lean.anyTy else dst
  let op := if node.layKind == .retag then .retag else shape.op
  emitConversion ⟨⟨src, hv⟩, ⟨dk, want⟩, edge, op, site⟩ (.conv node (.of y))

def asTyAt (site : Option Boundary.Site) (y0 : Var) (want : Ty) (edge : Hpl.Conversion.Edge) (expected : Option Ty.Lean) : M Var := do
  let y ← ren y0
  let hv ← tyOf y
  unless Ty.sameRep hv want do return ← convertAt site y hv want edge expected
  unless want == .obj do return y
  let src ← keyOf y
  unless src.explicit do return y
  let some k := src.mergeEvidence? (expected.getD src) | return y
  if k.anyHead || k.openVar then return y
  let target ← useSite site edge want k
  unless target.any Boundary.Site.slot do return y
  let cx ← read
  let some t := cx.want k | return y
  unless t.keptInSlot && !slotEnd cx.shaped (← originSite y) t do return y
  let z ← convertAt none y hv t .localValue (some k)
  convertAt target z t want edge (some k)

def asTy (y : Var) (want : Ty) (edge : Hpl.Conversion.Edge) (expected : Option Ty.Lean := none) : M Var :=
  asTyAt none y want edge expected

def constRead (x : Var) : M Bool := do
  match (← get).defs[x]? with
  | some (.prim f _) => pure (match (← read).exts[f]? with | some e => (e.kind matches .const ..) | none => false)
  | _ => pure false

def adaptHint (x : Var) : M Unit := do
  match (← get).hints[x]? with
  | none => pure ()
  | some h =>
    let tx ← tyOf x
    if Ty.sameRep tx h then pure ()
    else if tx != .obj then pure ()
    else if ← constRead x then pure ()
    else
      let x' ← asTy x h .localValue
      modify fun s => { s with ren := s.ren.insert x (.of x') }

def renOp (a : Operand) : M Operand := do
  let s ← get
  return a.subst fun v => s.ren.getD v (.of v)

def asTyOp (a : Operand) (want : Ty) (edge : Hpl.Conversion.Edge) (expected : Option Ty.Lean := none) (site : Option Boundary.Site := none) : M Operand := do
  let a' ← renOp a
  flagged { a' with var := a.var } (asTyAt site a.var want edge expected)

def newTy (x : Var) (t : Ty) : M Ty := return (← get).hints.getD x t

def deadProj (e : Expr) : M Bool := do
  match e with
  | .proj s y =>
    let y' ← ren y
    match ← tyOf y' with
    | .adt n | .sum n =>
      match (← get).ctorOf[y']? with
      | none => pure false
      | some i =>
        match (← adtInfo n).ctors.find? (·.cidx == i) with
        | none => pure false
        | some c => pure (!c.fields.any (·.1 == s))
    | .struct .. | .obj | .arr _ | .int | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => pure false
  | _ => pure false

def bindable (x : Var) (t t' : Ty) : M Unit := do
  let s ← get
  if !(t == .obj || t'.sameRep t) then
    bug s!"x_{x} : {t.show} bound as a {t'.show}"
  else if s.tys.contains x then bug s!"x_{x} is bound twice"
  else if x ≥ s.next then bug s!"x_{x} is not below the variables this pass makes"
  else pure ()

abbrev Bound := Option (Ty × Expr)

def bindE (x : Var) (t t' : Ty) (e' : Expr) : M Bound := do
  bindable x t t'
  setTy x t' e'
  pure (some (t', e'))

def aliasE (x : Var) (y : Operand) : M Bound := do
  modify fun s => { s with ren := s.ren.insert x y }
  pure none

def storedArrays (ctx : Ctx) (st : St) (body : Code) : List Var := Id.run do
  unless st.hints.any (fun _ t => t matches .arr _) && body.any (fun
    | .let _ _ _ (.conv c _) _ => c.planned && c.layKind == Conv.Kind.unbox && (c.held matches .arr _)
    | _ => false) do return []
  let flat (x : Var) := st.tys[x]? matches some (.arr _)
  let link (g : Graph Var) (x y : Var) :=
    let g := g.insert x (y :: g.getD x [])
    g.insert y (x :: g.getD y [])
  let mut g : Graph Var := {}
  let mut joins : HashMap JoinId (List (Var × Place.TL)) := {}
  let mut starts := []
  let mut ends := []
  let mut needsBox := []
  let mut pinned := ctx.params.filter flat
  for node in body.nodes do
    match node with
    | .let x t _ e _ =>
      match e with
      | .conv c y =>
        if c.layKind == Conv.Kind.unbox && (c.held matches .arr _) then
          if c.planned && !ctx.protectedLayout t.lay then starts := x :: starts else pinned := x :: pinned
        else if c.layKind == Conv.Kind.box && (c.held matches .arr _) then
          if c.planned then ends := y.var :: ends else pinned := y.var :: pinned
        else
          pinned := (x :: e.vars).filter flat ++ pinned
      | .op (.arr op _) xs =>
        let result := op.resAt .obj (.arr .obj) matches .arr _
        if st.made.contains x || (op matches .small _) then
          pinned := (x :: xs.map (·.var)).filter flat ++ pinned
        else
          if result then needsBox := x :: needsBox
          for (a, arg) in xs.zip (op.argTys .obj) do
            if arg matches .arr _ then
              if result then g := link g x a.var
              else if Rep.imageCost ctx.adts ctx.shaped [] t.lay != .bounded then needsBox := a.var :: needsBox
            else if flat a.var then pinned := a.var :: pinned
          if !result && flat x then pinned := x :: pinned
      | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj ..
      | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk ..
      | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. =>
        pinned := (x :: e.vars).filter flat ++ pinned
    | .jp j ps _ _ _ => joins := joins.insert j ps
    | .jmp j xs =>
      for (a, (p, t)) in xs.zip (joins.getD j []) do
        if t.lay matches .arr _ then g := link g p a.var
    | .cases x .. | .ret x => if flat x.var then pinned := x.var :: pinned
    | .unreachable | .inc .. | .dec .. => pure ()
  if starts.isEmpty then return []
  let stored := Graph.reach g ends
  let blocked := Graph.reach g (needsBox.filter (!stored.contains ·) ++ pinned)
  let eligible := Graph.reach g starts blocked.contains
  return st.hints.fold (init := []) fun keep x t =>
    if (t matches .arr _) && eligible.contains (st.ren.getD x (.of x)).var then x :: keep else keep

def distinct (l : List Lean.Name) : Bool :=
  (l.foldl (fun (st : HashSet Lean.Name × Bool) n => (st.1.insert n, st.2 && !st.1.contains n)) ({}, true)).2

end Hpl.Unbox
