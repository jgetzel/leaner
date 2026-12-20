module

public import Hpl.Pass.PassM
public import Hpl.Front.IR
public import Hpl.Pass.Unbox.Conv
import Hpl.Front.IRUtil
import Hpl.Front.CodeKit
import Hpl.Front.Rep
import Hpl.Pass.ArrayLength
import Hpl.Pass.Layout
import Hpl.Spec.Layout
import Hpl.Pass.Unbox.Analysis

public section

namespace Hpl.Unbox

def Error.err : Error → Pipeline.Err
  | e => match e.fail? with
    | some f => .fail f
    | none => .msg e.text

end Hpl.Unbox

namespace Hpl.Realize

open Std Hpl.Unbox

abbrev Convert := Bool → Var → Ty → Hpl.Conversion.Edge → Option Ty.Lean → M Var

structure Opts where
  skip : HashSet Ty.Key := {}
  updates : HashSet Ty := {}
  rebuild : Bool := true
  dce : Bool := true
  tidy : Bool := true

def subKey (k : Ty.Lean) (m : M Ty.Lean) : M Ty.Lean :=
  if k.explicit then m else tryCatch m fun _ => pure .erasedTy

def elemOf (k : Ty.Lean) : M Ty.Lean := subKey k (elemKey k)

def slotOf (e : Hpl.Conversion.End) (c : Nat) (s : Slot) : M Ty.Lean := subKey e.key (slotKey e c s)

def fieldOf (lay : Ty) (k : Ty.Lean) (c i : Nat) : M Ty.Lean := subKey k (fieldKey lay k c i)

def keyOrErased (y : Var) : M Ty.Lean := return ((← get).keys[y]?).getD .erasedTy

def unboxed (y : Var) (c : Hpl.Conversion) : M Var :=
  emitConversion { c with op := .unbox } (.unbox c.dst.lay (.of y))

def viaLean (y : Var) (c : Hpl.Conversion) : M Var := do
  let mid : Hpl.Conversion.End := ⟨c.src.key, .obj⟩
  let o ← emitConversion { c with op := .box, dst := mid, edge := .localValue, site := none } (.box c.src.lay (.of y))
  unboxed o { c with src := mid, site := none }

def ofFixed (rec : Convert) (y : Var) (k : Nat) (he e : Ty) (c : Hpl.Conversion) : M Var := do
  let src ← elemOf c.src.key
  let dst ← elemOf c.dst.key
  let a0 ← emit c.dst.key c.dst.lay (.op (.arr .mkEmpty e) [.of (← emit .natTy .obj (.lit (.nat k)))])
  (List.range k).foldlM (init := a0) fun a i => do
    let v ← rec true (← emit src he (.field i (.of y))) e (.element i) dst
    emit c.dst.key c.dst.lay (.op (.arr .push e) [.of a, .of v])

def structOfCtor (rec : Convert) (slot : Bool) (y : Var) (c : Hpl.Conversion) (r : Rec) : M (Option Var) := do
  match (← get).defs[y]? with
  | some (.ctor tag _ _ _ fs) =>
    if tag != r.cidx then return none
    let vs? ← r.fields.mapM fun (loc, ft) => do
      match fs.find? (·.1.sameAt loc) with
      | some (_, v) =>
        let key ← slotOf c.dst tag loc
        return some (← flagged v (rec (slot || r.paramAt loc) v.var ft (.field tag loc) key))
      | none => return none
    match vs?.mapM id with
    | some vs => return some (← emit c.dst.key c.dst.lay (.mk vs))
    | none => return none
  | _ => return none

def arrOfPrim (rec : Convert) (y : Var) (c : Hpl.Conversion) : M Var := do
  match c.dst.lay, (← get).defs[y]? with
  | .arr el, some (.prim f xs) =>
    if let some ext := (← read).exts[f]? then
      if let some op := ext.aop? then
        if (op == .replicate || op == .mkEmpty) && xs.length == ext.params.length then
          let args := (xs.zip ext.params).filter (!·.2.erased) |>.map (·.1)
          let tys := op.argTys el
          if args.length == tys.length then
            let vs ← (args.zip tys).zipIdx.mapM fun ((v, t), i) => do
              let key ← if i == 0 then pure Ty.Lean.natTy else elemOf c.dst.key
              flagged v (rec (i != 0) v.var t (.operation op i) key)
            return ← emit c.dst.key c.dst.lay (.op (.arr op el) vs)
    unboxed y c
  | _, _ => unboxed y c

def sumOfSum (rec : Convert) (y : Var) (c : Hpl.Conversion) (hn wn : Ty.Key) : M Var := do
  let cx ← read
  match (← get).defs[y]? with
  | some (.vmk tag fs) =>
    if let some ms := ctorMatch cx.adts tag hn wn then
      if let some wts := (cx.adts[wn]?).bind (·.vals[tag]?) then
        if ms.length == wts.length then
          let vs ← (ms.zip wts).mapM fun ((i, wf), ft) => do
            let some a := fs[i]? | bug s!"missing field {i} in constructor {tag} of {hn}"
            let key ← slotOf c.dst tag wf.lean
            flagged a (rec wf.param a.var ft (.field tag wf.lean) key)
          return ← emit c.dst.key c.dst.lay (.vmk tag vs)
    viaLean y c
  | _ => viaLean y c

def arrOfArr (y : Var) (c : Hpl.Conversion) (e : Ty) : M Var := do
  match (← get).defs[y]? with
  | some (.op (.arr .mkEmpty _) [v]) =>
    if Layout.has (← get).tys v.var .obj then emit c.dst.key c.dst.lay (.op (.arr .mkEmpty e) [v]) else viaLean y c
  | _ => viaLean y c

def usizeFits (f : Slot × Ty) : Bool :=
  match f.1 with
  | .usize j => Layout.slotHolds (.usize j) f.2
  | _ => true

private def directField (loc : Slot) (ft : Ty) : Bool :=
  match loc with
  | .obj _ => ft == .obj || (ft matches .struct .. | .sum _)
  | .usize _ => ft == .usize
  | .scalar .. => ft.isScalar

private def directArgs (s : St) (r : Rec) (ys : List Operand) : Bool :=
  (r.lean matches .ctor _) && ys.length == r.fields.length && (ys.zip r.fields).all fun (x, loc, ft) =>
    Layout.has s.tys x.var ft && s.keys[x.var]?.any fun key =>
      directField loc ft || ((loc matches .obj _) && ft.isScalar && !key.isNat)

private def sumCtor? (o : Opts) (cx : Ctx) (s : St) (key : Ty.Key) (tag : Nat) (ys : List Operand) : Option Rec := do
  let a ← cx.adts[key]?
  let r ← a.ctors[tag]?
  guard (a.byValue && !o.skip.contains key && r.lean == .ctor tag && directArgs s r ys)
  return r

def rebuilds (o : Opts) (cx : Ctx) (s : St) : Nat → Bool → Var → Ty → Bool
  | 0, _, _, _ => false
  | fuel + 1, slot, y, t =>
    match s.defs[y]?, t with
    | some (.conv _ _), _ =>
      let k := (s.keys[y]?).getD .anyTy
      let outer : Conv := { src := t, dst := .obj, slot }
      (inverse? cx s y outer k).isSome
    | some (.vmk tag ys), .sum key => (sumCtor? o cx s key tag ys).isSome
    | some (.mk ys), .struct nm rc =>
      !o.skip.contains nm && (Ty.struct nm rc).fixed?.isNone &&
        (directArgs s rc ys ||
          rc.fields.length == ys.length && rc.fields.all usizeFits && ys.all (fun a => s.keys.contains a.var) &&
          (rc.fields.zip ys).any fun ((sl, ft), a) => match sl with
            | .obj _ => ft != .obj && rebuilds o cx s fuel (slot || rc.paramAt sl) a.var ft
            | .usize _ | .scalar .. => false)
    | _, _ => catchall% false

private def recordArgs (o : Opts) (slot : Bool) (y : Var) (src : Hpl.Conversion.End) (rc : Rec) : M (Option (List Operand)) := do
  let s ← get
  let cx ← read
  if let some (.mk ys) := s.defs[y]? then
    return if rebuilds o cx s asTyFuel slot y src.lay then some ys else none
  unless o.updates.contains src.lay && cx.nested do return none
  let some keys := rc.fields.zipIdx.mapM (fun (_, i) => cx.datas.valueField? cx.adts src.lay src.key rc.cidx i) | return none
  return some (← (rc.fields.zip keys).zipIdx.mapM fun (((_, ft), k), i) => do
    return .of (← emit k ft (.field i (.of y))))

private def ctorArgs (o : Opts) (slot : Bool) (y : Var) (src : Hpl.Conversion.End) : M (Option (Rec × List Operand)) := do
  match src.lay with
  | .struct _ r => return (← recordArgs o slot y src r).map (r, ·)
  | .sum key =>
    let s ← get
    let some (.vmk tag ys) := s.defs[y]? | return none
    return (sumCtor? o (← read) s key tag ys).map (·, ys)
  | _ => catchall% return none

def ctorOfMk (o : Opts) (rec : Convert) (slot : Bool) (y : Var) (c : Hpl.Conversion) : M (Option Var) := do
  unless o.rebuild do return none
  let some (rc, ys) ← ctorArgs o slot y c.src | return none
  let fs ← withReader (fun cx => { cx with nested := true }) <| (rc.fields.zip ys).mapM fun ((sl, ft), a) => match sl with
    | .usize j => pure ((.usize j : Slot), a)
    | .scalar w off _ => pure (.scalar w off ft, a)
    | .obj j => do
      if ft == .obj then return (.obj j, a)
      return (.obj j, ← flagged a (rec (slot || rc.paramAt sl) a.var .obj (.field rc.cidx sl) (← keyOf a.var)))
  let v ← emit c.dst.key .obj (.ctor rc.cidx rc.leanHdr.objs rc.leanHdr.usize rc.leanHdr.ssize fs)
  unless (← read).nested do modify fun s => { s with logs := s.logs.push (v, c.src.lay) }
  return some v

def ofCtorFields (adts : HashMap Ty.Key AdtInfo) (hn : Ty.Key) (wr : Rec) : Except String (List (Ty × Rec.Field)) := do
  let some a := adts[hn]? | throw s!"no layout for {hn}"
  let some c := a.ctors.find? (·.cidx == wr.cidx) | throw s!"constructor {wr.cidx} of {hn}"
  wr.fields.mapM fun (loc, ft) => do
    match c.placed.find? (·.lean.sameAt loc) with
    | some f => pure (ft, f)
    | none => throw s!"no field at {repr loc} in {hn}"

def step (o : Opts) (rec : Convert) (slot : Bool) (y0 : Var) (want : Ty) (edge : Hpl.Conversion.Edge) (expected : Option Ty.Lean) : M Var := do
  let y ← ren y0
  let hv ← tyOf y
  if Ty.sameRep hv want then return y
  let src ← keyOrErased y
  let dst := expected.getD src
  let node : Conv := { src := hv, dst := want, slot := slot && (hv == .obj || want == .obj) }
  if let some z := inverse? (← read) (← get) y node dst then return z
  let plan (op : Hpl.Conversion.Op) : Hpl.Conversion := ⟨⟨src, hv⟩, ⟨dst, want⟩, edge, op, none⟩
  let convert := emitConversion (plan (node.kind dst).op) (.conv node (.of y))
  if node.layKind == .retag then return ← convert
  let shape ← shapeOf y hv want
  match shape with
  | .same => return y
  | .toFixedArr k he e | .toFixedFixed k he e =>
    let sk ← elemOf src
    let dk ← elemOf dst
    let vs ← (List.range k).mapM fun i => do
      let v ← if hv.fixed?.isSome then emit sk he (.field i (.of y)) else
        emit sk he (.op (.arr .uget he) [.of y, .of (← emit .usizeTy .usize (.lit (.int .usize i)))])
      rec true v e (.element i) dk
    emit dst want (.mk (vs.map Operand.of))
  | .ofFixed k he e => ofFixed rec y k he e (plan .ofFixed)
  | .unbox =>
    let c := plan .unbox
    match want with
    | .struct _ r => do
      match ← structOfCtor rec slot y c r with
      | some v => return v
      | none => convert
    | .arr _ => arrOfPrim rec y c
    | _ => catchall% convert
  | .box =>
    let c := plan .box
    if let some v ← ctorOfMk o rec slot y c then return v
    convert
  | .fields fs =>
    let .struct _ r := hv | bug s!"field conversion from {hv.show}"
    let vs ← fs.mapM fun (i, ht, wt) => do
      let sk ← fieldOf hv src r.cidx i
      let dk ← fieldOf want dst r.cidx i
      rec ((r.fields[i]?).any (r.paramAt ·.1)) (← emit sk ht (.field i (.of y))) wt (.component i) dk
    emit dst want (.mk (vs.map Operand.of))
  | .ofCtor hn wr =>
    let fs ← match ofCtorFields (← read).adts hn wr with
      | .ok fs => pure fs
      | .error m => bug m
    let c ← ctorFor y hn
    if c.cidx != wr.cidx then bug s!"constructor {c.cidx} of {hn} where constructor {wr.cidx} of {want.key} is expected (x_{y})"
    let args := match (← get).defs[y]? with | some (.ctor _ _ _ _ fs) => fs | _ => []
    let vs ← fs.mapM fun (ft, f) => do
      let dk ← slotOf ⟨dst, want⟩ wr.cidx f.lean
      match args.find? (·.1 == f.ours) with
      | some (_, v) => flagged v (rec f.param v.var ft (.field wr.cidx f.lean) dk)
      | none =>
        if projFits f.ours f.ty then
          let sk ← slotOf ⟨src, hv⟩ wr.cidx f.lean
          return .of (← rec f.param (← emit sk f.ty (.proj f.ours (.of y))) ft (.field wr.cidx f.lean) dk)
        else bug s!"the field at {repr f.ours} of {hn} is held as a {f.ty.show} (x_{y})"
    emit dst want (.mk vs)
  | .sums hn wn => sumOfSum rec y (plan .sum) hn wn
  | .viaLean =>
    let c := plan .rebuild
    match want, hv with
    | .arr e, .arr _ => arrOfArr y c e
    | _, _ => catchall% viaLean y c

def stepF (o : Opts) : Nat → Convert
  | 0 => fun _ y want _ _ => bug s!"the conversion of x_{y} to a {want.show} nests deeper than {asTyFuel} layouts"
  | fuel + 1 => step o (stepF o fuel)

def realizes : Conv.Kind → Bool
  | .reshape | .box | .unbox => true
  | .rebox | .natBox | .natSmall | .retag => false

def realizeLet (o : Opts) (c : Conv) (y : Operand) (key : Ty.Lean) : M (Option (Array (Var × Place.TL × Expr) × Expr × Option Var)) := do
  if !realizes (c.kind key) then return none
  let r ← flagged y (stepF o asTyFuel c.slot y.var c.dst (c.edge.getD .localValue) (some key))
  let pre ← takePre
  let same := match pre.toList with
    | [(v, _, .conv c' y')] => v == r.var && r.cast.isNone && c'.src == c.src && c'.dst == c.dst && c'.slot == c.slot && y'.var == y.var && y'.cast == y.cast
    | _ => false
  if same then return none
  match pre.back? with
  | some (v, _, e) =>
    if v == r.var && r.cast.isNone then
      return some (pre.pop, (match e with | .conv c' y' => .conv { c' with sites := c.sites, edge := c.edge } y' | _ => e), some v)
    else return some (pre, .var r, none)
  | none => return some (pre, .var r, none)

def bindLet (x : Var) (t : Place.TL) (e : Expr) : M Unit := do
  setTy x t.lay e
  modify fun s => { s with keys := s.keys.insert x t.key }
  if let .var z := e then
    if z.cast.isNone then modify fun s => { s with ren := s.ren.insert x z }

def alts (x : Var) (track : Bool) : List (Nat × M Code) → M (List (Nat × Code))
  | [] => pure []
  | (tag, a) :: r => do
    (if track then modify fun s => { s with ctorOf := s.ctorOf.insert x tag } else pure () : M Unit)
    let a' ← a
    let r' ← alts x track r
    pure ((tag, a') :: r')

def sub (a : Operand) : M Operand := do
  let r := (← get).ren
  pure (if r.isEmpty then a else a.subst fun v => r.getD v (.of v))

private structure SumField where
  index : Nat
  src : Hpl.Conversion.End
  dst : Hpl.Conversion.End
  slot : Slot
  param : Bool

private def sumFields? (cx : Ctx) (c : Conv) (src dst : Ty.Lean) : Option (List (List SumField)) := do
  let .sum hn := c.src | none
  let .sum wn := c.dst | none
  guard (hn.sameFamily wn && (src.mergeEvidence? dst).isSome)
  let h ← cx.adts[hn]?
  let w ← cx.adts[wn]?
  guard (h.byValue && w.byValue && !h.ctors.isEmpty && h.ctors.length == w.ctors.length)
  h.ctors.zipIdx.mapM fun (r, tag) => do
    let u ← w.ctors[tag]?
    guard (r.lean == .ctor tag && u.lean == .ctor tag && r.leanHdr == u.leanHdr)
    let fields ← ctorMatch cx.adts tag hn wn
    guard (fields.length == r.fields.length)
    fields.mapM fun (i, wf) => do
      let (slot, ht) ← r.fields[i]?
      guard (r.paramAt slot == wf.param && Conversion.lossless ht wf.ty)
      let sk ← cx.datas.keyAt src (some tag) slot c.src
      let dk ← cx.datas.keyAt dst (some tag) wf.lean c.dst
      guard (sk.mergeEvidence? dk).isSome
      return ⟨i, ⟨sk, ht⟩, ⟨dk, wf.ty⟩, wf.lean, wf.param⟩

private def dynamicSum (o : Opts) (first : Thunk JoinId) (x : Var) (t : Place.TL) (c : Conv)
    (y : Operand) (k : M Code) : M (Option Code) := do
  unless c.src != c.dst && c.mode == .copy && c.dst == t.lay && (← tyOf y.var) == c.src do return none
  if (← get).defs[y.var]? matches some (.vmk ..) then return none
  let some cs := sumFields? (← read) c (← keyOrErased y.var) t.key | return none
  setTy x t.lay
  modify fun s => { s with keys := s.keys.insert x t.key, realized := true }
  let body ← k
  let j := first.get + x
  let jump (v : Var) : Code := match body with
    | .jmp target [a] => if a.var == x then .jmp target [{ a with var := v }] else .jmp j [.of v]
    | .ret a => if a.var == x then .ret { a with var := v } else .jmp j [.of v]
    | _ => catchall% .jmp j [.of v]
  let arms ← cs.zipIdx.mapM fun (fields, tag) => do
    let vs ← fields.mapM fun f => do
      let v ← emit f.src.key f.src.lay (.vfield tag f.index y)
      return Operand.of (← stepF o asTyFuel f.param v f.dst.lay (.field tag f.slot) f.dst.key)
    let r ← emit t.key t.lay (.vmk tag vs)
    return (tag, Code.wrapPlainArr (← takePre) (jump r))
  let branch := Code.cases y arms none
  return some (if branch.jumpsTo j then .jp j [(x, t)] {} body branch else branch)

def go (o : Opts) (c : Code) : M Code :=
  let first := Thunk.mk fun _ => c.maxJoin + 1
  Code.para (fun _ fc => match fc with
  | .let x t ct e k => do
    let e ← e.traverseOps fun _ _ a => sub a
    if let .conv c y := e then
      if !ct && (c.src matches .sum _) && (c.dst matches .sum _) then
        if let some code ← dynamicSum o first x t c y k then return code
    let r ← match e with
      | .conv c y => realizeLet o c y t.key
      | _ => pure none
    match r with
    | none =>
      bindLet x t e
      pure (.let x t ct e (← k))
    | some (pre, .var z, _) =>
      setTy x t.lay
      modify fun s => { s with ren := s.ren.insert x z, keys := s.keys.insert x t.key, realized := true }
      pure (Code.wrapPlainArr pre (← k))
    | some (pre, e', popped) =>
      if let some v := popped then
        modify fun s => { s with logs := s.logs.map fun (w, l) => (if w == v then x else w, l) }
      unless e' matches .conv .. do modify fun s => { s with made := s.made.insert x }
      modify fun s => { s with realized := true }
      bindLet x t e'
      pure (Code.wrapPlainArr pre (.let x t ct e' (← k)))
  | .jp j ps jc b k => do
    for (p, t) in ps do
      setTy p t.lay
      modify fun s => { s with keys := s.keys.insert p t.key }
    pure (.jp j ps jc (← b) (← k))
  | .cases x as dflt => do
    let x ← sub x
    let outer := (← get).ctorOf
    let lay := ((← get).tys[x.var]?).getD .obj
    let as' ← alts x.var (lay matches .obj | .adt _ | .sum _) as
    modify fun s => { s with ctorOf := outer }
    let d' ← match dflt with
      | some d => some <$> d
      | none => pure none
    pure (.cases x as' d')
  | .jmp j xs => do pure (.jmp j (← xs.mapM sub))
  | .ret x => do pure (.ret (← sub x))
  | .unreachable => pure .unreachable
  | .inc x n k => do pure (.inc (← sub (.of x)).var n (← k))
  | .dec x k => do pure (.dec (← sub (.of x)).var (← k))) c

def needs (b : Code) : Bool :=
  b.any fun | .let _ _ _ (.conv c _) _ => realizes c.layKind | _ => catchall% false

def run (o : Opts) (ctx : Ctx) (params : List (Var × Place.TL)) (next : Nat) (b : Code) : Except Error (Code × St) := do
  let tys : HashMap Var Ty := params.foldl (fun m (x, t) => m.insert x t.lay) {}
  let keys : HashMap Var Ty.Lean := params.foldl (fun m (x, t) => m.insert x t.key) {}
  let (body, st) ← ((go o b).run { ctx with params := params.map (·.1) }).run { next, tys, keys }
  return (if o.dce && st.realized then (Code.dce (pure? ctx.onces st.keys) body).1 else body, st)

def ctxOf (word : Nat) (p : Program) : Ctx :=
  { decl := .anonymous, word, sigs := p.decls.foldl (fun m d => m.insert d.name (d.formals.map (·.tl.lay), d.ret.lay)) {}, workers := {},
    exts := p.extMap, ret := .obj, adts := p.adtMap, shaped := Ty.leanShaped p.adtMap, datas := p.datas,
    onces := p.decls.foldl (fun s d => if d.once then s.insert d.name else s) {} }

private def directRecord (skip : HashSet Ty.Key) (t : Ty) : Bool :=
  t.every {} { arr := false, adt := false, sum := false } fun
    | .struct key r => !skip.contains key && (r.lean matches .ctor _) && r.fields.all fun (loc, ft) => directField loc ft
    | _ => catchall% true

private def recordUpdates (skip : HashSet Ty.Key) (body : Code) : HashSet Ty :=
  let read := body.fold (fun (s : HashSet Ty) c => match c with
    | .let _ _ _ (.conv cv _) _ =>
      if cv.layKind == .unbox && (cv.dst matches .struct ..) then s.insert cv.dst else s
    | _ => catchall% s) {}
  if read.isEmpty then {} else
  body.fold (fun (s : HashSet Ty) c => match c with
    | .let _ _ _ (.conv cv _) _ =>
      if cv.layKind == .box && read.contains cv.src && directRecord skip cv.src then
        cv.src.fold {} { arr := false, adt := false, sum := false } (fun s t => if t matches .struct .. then s.insert t else s) s
      else s
    | _ => catchall% s) {}

private def joinValues (d : Decl) : Code := Id.run do
  let js := d.body.joins
  if js.isEmpty then return d.body
  let tys := d.tlMap
  if tys.size != d.binders.length || (HashSet.ofList (js.map (·.1))).size != js.length then return d.body
  let args := d.body.jumps.foldl (fun (m : HashMap JoinId (Option (List Operand))) (j, xs) =>
    m.insert j (if m.contains j then none else some xs)) {}
  let fits (ps : List (Var × Place.TL)) (xs : List Operand) :=
    ps.length == xs.length && (ps.zip xs).all fun ((_, t), x) =>
      x.cast.isNone && tys[x.var]?.any fun u => t.key == u.key && t.ty == u.ty && t.lay.sameStorage u.lay
  return Code.walk (ρ := HashMap JoinId (List (Var × Place.TL) × Code)) (fun env c fc => match fc with
    | .jp j ps jc b k =>
      let b := b env
      if (args[j]?.join).any (fits ps) && !b.jumpsTo j then
        k (env.insert j (ps, b))
      else .jp j ps jc b (k env)
    | .jmp j xs => match env[j]? with
      | some (ps, b) => (ps.zip xs).foldr (fun ((x, t), a) k => .let x t false (.var a) k) b
      | none => c
    | .let x t ct e k => .let x t ct e (k env)
    | .cases x alts d => .cases x (alts.map fun (i, a) => (i, a env)) (d.map (· env))
    | .inc x n k => .inc x n (k env)
    | .dec x k => .dec x (k env)
    | .ret .. | .unreachable => c) {} d.body

private def finish (lengths : Option ArrayLength.Context) (tidy : Bool) (dead : Var → Expr → Bool)
    (body : Code) : Code :=
  match lengths with
  | some ctx => (ctx.finish? tidy dead body).getD body
  | none => if tidy then (body.dce dead).1 else body

private def declCore (o : Opts) (base : Ctx) (lengths : Option ArrayLength.Context)
    (d : Decl) : Except Error (Decl × Array String) := do
  if !needs d.body then
    unless o.dce do return (d, #[])
    let some lengths := lengths | return (d, #[])
    let keys := Thunk.mk fun _ => d.keyMap
    let some body := lengths.finish? false (fun x e => pure? base.onces keys.get x e) d.body | return (d, #[])
    return ({ d with body }, #[])
  let ctx := { base with decl := d.name, self := d.name, ret := d.ret.lay, result := d.ret.key }
  let updates := if o.rebuild then recordUpdates o.skip d.body else {}
  let d ← if !updates.isEmpty then Unbox.cellReads (some ctx) { d with body := joinValues d } else pure d
  let (body, st) ← run { o with updates, dce := false } ctx d.params d.firstVar d.body
  let body := if o.dce then finish lengths (o.tidy || st.realized) (pure? ctx.onces st.keys) body else body
  let d ← Unbox.cellReads (some ctx) { d with body }
  return (d, st.logs.map fun (x, t) => s!"rebox\t{d.name}\tx_{x}\t{t.show}")

def decl (o : Opts) (base : Ctx) (d : Decl) : Except Error (Decl × Array String) :=
  declCore o base none d

def seenBody (base : Ctx) (d : Decl) : Code :=
  match decl { rebuild := false } base d with
  | .ok (d', _) => d'.body
  | .error _ => d.body

def program (rebuild : Bool) (word : Nat) (p : Program) : Except Error (Program × Array String) := do
  let o : Opts := { skip := p.unboxed.foldl (·.insert ·) {}, rebuild, tidy := rebuild }
  let base := ctxOf word p
  let lengths := ArrayLength.Context.of base.exts word
  let rs ← p.decls.mapM (declCore o base (some lengths))
  return (p.withDecls (rs.map (·.1)), rs.foldl (fun log r => log ++ r.2) #[])

end Hpl.Realize

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

@[expose] def realize : Pass Unit Unit phU phU where
  name := "realize"
  Params := Bool × Nat
  params c _ := (!c.flags.off .rebox, c.flags.word)
  run := fun (rebuild, word) _ p => do
    match Realize.program rebuild word p with
    | .ok r => return (.out (← logged r), ())
    | .error e => throw e.err

end Hpl.Pipeline.Passes
