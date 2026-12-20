module

public import Hpl.Pass.PlaceElab
public import Hpl.Pass.PlaceCheck
import Hpl.Pass.PlaceSub
import Hpl.Pass.Place

public section

set_option autoImplicit false

namespace Hpl.Place
open Std

private def uses (c : Code) : List Operand := c.fold (fun l c => match c with
  | .let _ _ _ e _ => e.ops ++ l
  | .jmp _ xs => xs ++ l
  | .cases x .. | .ret x => x :: l
  | .jp .. | .unreachable | .inc .. | .dec .. => l) []

def carried (stage : String) (P Q : Program) (detail : Lean.Name → Bool) : Array String := Id.run do
  let lets (d : Decl) : HashMap Var (Bool × String) := d.body.fold (fun m c => match c with
    | .let x _ ct e _ => m.insert x (ct, ekind e)
    | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => m) {}
  let useCnt (d : Decl) : HashMap Var (Nat × Nat) := (uses d.body).foldl (fun m a =>
    let p := m.getD a.var (0, 0)
    m.insert a.var (p.1 + 1, if a.cast.isSome then p.2 + 1 else p.2)) {}
  let qd : HashMap Lean.Name Decl := Q.declMap
  let bump (m : HashMap String Nat) (k : String) : HashMap String Nat := m.insert k (m.getD k 0 + 1)
  let mut mLost := 0
  let mut mGone := 0
  let mut fLost := 0
  let mut fGone := 0
  let mut kinds : HashMap String Nat := {}
  let mut out : Array String := #[]
  let mut mGained := 0
  let mut mNew := 0
  let mut fNewTy := 0
  let known : HashSet String := P.decls.foldl (fun s d =>
    let s := (uses d.body).foldl (fun s a => match a.cast with | some t => s.insert (ltyName t) | none => s) s
    d.body.fold (fun s c => match c with
      | .let _ tl ct _ _ => if ct then s.insert (ltyName tl.ty) else s
      | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => s) s) {}
  let pd : HashMap Lean.Name Decl := P.declMap
  for d' in Q.decls do
    let l := (pd[d'.name]?).map lets
    for (x, p') in (lets d').toList do
      if p'.1 then
        match l.bind (·[x]?) with
        | some p =>
          if !p.1 then
            mGained := mGained + 1
            if detail d'.name then out := out.push s!"types-carry-gained\t{stage}\tmark\t{d'.name}\t{x}\t{p.2} -> {p'.2}"
        | none => mNew := mNew + 1
    for a in uses d'.body do
      if let some t := a.cast then
        unless known.contains (ltyName t) do
          fNewTy := fNewTy + 1
          if detail d'.name then out := out.push s!"types-carry-gained\t{stage}\tflag\t{d'.name}\t{a.var}\t{ltyName t}"
  for d in P.decls do
    match qd[d.name]? with
    | none =>
      mGone := mGone + d.body.marks
      fGone := fGone + d.body.flags
    | some d' =>
      let l' := lets d'
      for (x, p) in (lets d).toList do
        if p.1 then
          match l'[x]? with
          | some p' =>
            if !p'.1 then
              mLost := mLost + 1
              kinds := bump kinds s!"{p.2} -> {p'.2}"
              if detail d.name then out := out.push s!"types-carry-lost\t{stage}\tmark\t{d.name}\t{x}\t{p.2} -> {p'.2}"
          | none => mGone := mGone + 1
      let u' := useCnt d'
      for (x, p) in (useCnt d).toList do
        let p' := u'.getD x (0, 0)
        if p'.2 < p.2 then
          let lost := min p.2 p'.1 - p'.2
          fLost := fLost + lost
          fGone := fGone + (p.2 - p'.2 - lost)
          if lost > 0 && detail d.name then out := out.push s!"types-carry-lost\t{stage}\tflag\t{d.name}\t{x}\t{p.2}/{p.1} -> {p'.2}/{p'.1}"
  let head := s!"types-carry\t{stage}\tmarks-lost\t{mLost}\tmarks-gone\t{mGone}\tflags-lost\t{fLost}\tflags-gone\t{fGone}\tmarks-gained\t{mGained}\tmarks-new\t{mNew}\tflag-types-new\t{fNewTy}"
  return #[head] ++ (kinds.toList.map fun p => s!"types-carry-kind\t{stage}\t{p.1}\t{p.2}").toArray ++ out

def castSites (c : Code) : List (Bool × LTy) := c.collect fun
  | .let _ t ct e _ => (if ct then [(true, t.ty)] else []) ++ e.ops.filterMap (·.cast.map (false, ·))
  | .jmp _ xs => xs.filterMap (·.cast.map (false, ·))
  | .cases x .. | .ret x => (x.cast.map (false, ·)).toList
  | .jp .. | .inc .. | .dec .. | .unreachable => []

def castTails (c : Code) : Nat := c.fold (fun n c => match c with
  | .let x _ ct (.call ..) (.ret y) => if x == y.var && (ct || y.cast.isSome) then n + 1 else n
  | .let .. | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => n) 0

private def consistent : Nat → LTy → LTy → Bool
  | 0, _, _ => true
  | n + 1, a, b =>
    a == .any || b == .any || a == b ||
      match a, b with
      | .array e, .array e' => consistent n e e'
      | .data c as, .data c' bs => c == c' && as.length == bs.length && (as.zip bs).all fun p => consistent n p.1 p.2
      | .var i as, .var j bs => i == j && as.length == bs.length && (as.zip bs).all fun p => consistent n p.1 p.2
      | .fn ps r, .fn qs s => ps.isEmpty || qs.isEmpty || (ps.length == qs.length && consistent n r s && (ps.zip qs).all fun p => consistent n p.1 p.2)
      | .lam k e, .lam k' e' => k == k' && consistent n e e'
      | _, _ => false

def Types.apart (G : Types) (h w : LTy) : Bool := !G.le h w && !G.le w h && !consistent tyFuel h w

def castCensus (stage : String) (P : Program) : String :=
  let ss := P.decls.flatMap fun d => castSites d.body
  let n (mark : Bool) (p : LTy → Bool) := (ss.filter fun s => s.1 == mark && p s.2).length
  let data : LTy → Bool := fun t => t matches .data ..
  let arr : LTy → Bool := fun t => t matches .array _
  let open_ : LTy → Bool := fun t => !t.closed
  let G := Types.ofProgram P
  let apart := (P.decls.map fun d =>
    let tys : HashMap Var LTy := d.foldBinders (fun m x t => m.insert x t.ty) {}
    ((uses d.body).filter fun a => match a.cast, tys[a.var]? with
      | some w, some h => G.apart h w
      | _, _ => false).length).sum
  s!"types-casts\t{stage}\tflags\t{n false fun _ => true}\tflags-data\t{n false data}\tflags-array\t{n false arr}\tflags-var\t{n false open_}\tmarks\t{n true fun _ => true}\tmarks-data\t{n true data}\tmarks-array\t{n true arr}\tmarks-var\t{n true open_}\ttails\t{(P.decls.map fun d => castTails d.body).sum}\tflags-apart\t{apart}"

def castApart (stage : String) (P : Program) : List String :=
  let G := Types.ofProgram P
  P.decls.flatMap fun d =>
    let tys : HashMap Var LTy := d.foldBinders (fun m x t => m.insert x t.ty) {}
    (uses d.body).filterMap fun a => match a.cast, tys[a.var]? with
      | some w, some h => if G.apart h w then some s!"types-apart\t{stage}\t{d.name}\t{a.var}\t{ltyName h}\t{ltyName w}" else none
      | _, _ => none

def scalarUp (stage : String) (P : Program) : List String :=
  let G := Types.ofProgram P
  let Q := castify {} P true
  let hist : HashMap String Nat := Q.1.decls.foldl (fun m d =>
    let tys : HashMap Var LTy := d.foldBinders (fun m x t => m.insert x t.ty) {}
    (uses d.body).foldl (fun m a => match a.cast, tys[a.var]? with
      | some w, some h => if G.le h w && !G.leStrict h w then bump m s!"{ltyName h} -> {ltyName w}" else m
      | _, _ => m) (
        let old : HashSet Var := ((P.decl? d.name).map fun o => (sites [] o.body).foldl (fun s st => match st with
          | .bind _ x _ ct _ => if ct then s.insert x else s
          | .jp .. | .jmp .. | .ret _ => s) {}).getD {}
        (sites [] d.body).foldl (fun m st => match st with
          | .bind _ x tl ct e => if ct && !old.contains x then bump m s!"let {ekind e} : {ltyName tl.ty}" else m
          | .jp .. | .jmp .. | .ret _ => m) m)) {}
  let at_ : List String := Q.1.decls.flatMap fun d =>
    let tys : HashMap Var LTy := d.foldBinders (fun m x t => m.insert x t.ty) {}
    (uses d.body).filterMap fun a => match a.cast, tys[a.var]? with
      | some w, some h => if G.le h w && !G.leStrict h w && w != .data "PUnit" [] then some s!"types-scalar-up-site\t{stage}\t{d.name}\t{a.var}\t{ltyName h}\t{ltyName w}" else none
      | _, _ => none
  s!"types-scalar-up\t{stage}\t{Q.2}" :: at_.take 24 ++
    ((hist.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)).take 16).map fun p => s!"types-scalar-up-kind\t{stage}\t{p.1}\t{p.2}"

def markKinds (stage : String) (P : Program) : List String :=
  let hist : HashMap String Nat := P.decls.foldl (fun m d => (sites [] d.body).foldl (fun m st => match st with
    | .bind _ _ tl ct e =>
      if ct then bump m (match e with
        | .call g _ => s!"call {if (P.declMap.contains g) then "local" else g.toString} : {ltyName tl.ty}"
        | .prim g _ => s!"prim {g} : {ltyName tl.ty}"
        | .op (.clo o@(.call _)) _ => s!"prim {o.ext.name} : {ltyName tl.ty}"
        | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => catchall% ekind e)
      else m
    | .jp .. | .jmp .. | .ret _ => m) m) {}
  ((hist.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)).take 30).map fun p => s!"types-mark-kind\t{stage}\t{p.1}\t{p.2}"

def neverLets (stage : String) (P : Program) : String :=
  let n := P.decls.foldl (fun n d => (sites [] d.body).foldl (fun n st => match st with
    | .bind _ _ tl _ _ => if tl.ty.hasNever then n + 1 else n
    | .jp .. | .jmp .. | .ret _ => n) n) 0
  s!"types-never\t{stage}\tlets\t{n}"

def census (stage : String) (P : Program) (detail : Lean.Name → Bool) (cfg : Cfg := {}) : Array String := Id.run do
  let c1 := Cx.of P cfg true
  let v1 := c1.violations
  let P1 := elaborate cfg P
  let ci := Cx.of P1 cfg true
  let vi := ci.violations
  let lays0 := ((Cx.of P1 cfg false).violations.filter fun v => v.clause == "lays" || v.clause == "ret-lays").size
  let (Q, changed, opn) := closeLoop cfg true 4096 P1
  let cq := Cx.of Q cfg true
  let cr := Cx.of (closeLoop cfg true 4096 P).1 cfg true
  let lostBy (c : Cx) : Nat := P.decls.foldl (fun n d => (Decl.binders d).foldl (fun n q =>
    if q.2.lay.holds && hasPlaces q.2.ty && !hasPlaces (((c.vars[(d.name, q.1)]?).map (·.ty)).getD .any) then n + 1 else n) n) 0
  let flags := P.decls.foldl (fun n d => n + d.body.flags) 0
  let marks := P.decls.foldl (fun n d => n + d.body.marks) 0
  let mut binders := 0
  let mut heap := 0
  let mut any0 := 0
  let mut any1 := 0
  let mut places0 := 0
  let mut places1 := 0
  let mut lost := 0
  let mut gained := 0
  let mut coarser := 0
  let mut finer := 0
  let mut out : Array String := #[]
  for d in P.decls do
    for q in Decl.binders d do
      binders := binders + 1
      if q.2.lay.holds then
        heap := heap + 1
        let t0 := q.2.ty
        let t1 := ((cq.vars[(d.name, q.1)]?).map (·.ty)).getD .any
        if t0 == .any then any0 := any0 + 1
        if t1 == .any then any1 := any1 + 1
        if hasPlaces t0 then places0 := places0 + 1
        if hasPlaces t1 then places1 := places1 + 1
        if t1 != t0 then
          if hasPlaces t0 && !hasPlaces t1 then lost := lost + 1
          else if !hasPlaces t0 && hasPlaces t1 then gained := gained + 1
          else if hasPlaces t0 && cq.G.le t0 t1 then coarser := coarser + 1
          else if hasPlaces t0 then finer := finer + 1
          if detail d.name then out := out.push s!"types-changed\t{stage}\t{d.name}\t{q.1}\t{ltyName t0}\t{ltyName t1}"
  for d in P.decls do
    if detail d.name then
      let T (y : Var) : LTy := ((cq.vars[(d.name, y)]?).map (·.ty)).getD .any
      for s in sites [] d.body do
        match s with
        | .bind K x tl _ e =>
          if hasPlaces tl.ty && T x == .any then
            let es := edgesWith cq.G cfg (fun y => if y == x then some tl else cq.vars[(d.name, y)]?) K x e
            let srcs := es.map fun p => s!"{p.1}:{ltyName (T p.1)}"
            let callee := match e with
              | .call g _ => s!" {g} ret={ltyName (((cq.decls[g]?).map fun (gd : Decl) => gd.ret.ty).getD .any)}"
              | .prim g _ => s!" {g}"
              | .op (.clo o@(.call _)) _ => s!" {o.ext.name}"
              | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => catchall% ""
            out := out.push s!"types-any\t{stage}\t{d.name}\t{x}\t{ekind e}{callee}\t{srcs}"
        | .jp .. | .jmp .. | .ret _ => pure ()
  let mut why : HashMap String Nat := {}
  let mut byFn : HashMap String Nat := {}
  let mut ocnt : HashMap String Nat := {}
  let ow := c1.openWhy
  for d in P.decls do
    if let some r := ow[d.name]? then
      for q in d.params do
        if q.2.lay.holds && !hasPlaces q.2.ty && q.2.ty != .leaf then
          ocnt := bump ocnt s!"{r}\t{((d.made.map (·.2.tag)).getLast?).getD "source"}\t{ltyName q.2.ty} @ {layName q.2.lay}"
  for d in P.decls do
    let T (y : Var) : LTy := ((cq.vars[(d.name, y)]?).map (·.ty)).getD .any
    for q in Decl.binders d do
      if q.2.lay.holds && hasPlaces q.2.ty && !hasPlaces (T q.1) then byFn := bump byFn d.name.toString
    for q in d.params do
      if q.2.lay.holds && hasPlaces q.2.ty && !hasPlaces (T q.1) then why := bump why "param"
    for s in sites [] d.body do
      match s with
      | .bind K x tl _ e =>
        if tl.lay.holds && hasPlaces tl.ty && !hasPlaces (T x) then
          let es := edgesWith cq.G cfg (fun y => if y == x then some tl else cq.vars[(d.name, y)]?) K x e
          let anySrc := es.any fun p => T p.1 == .any
          let k := match e with
            | .call g _ => if cq.decls.contains g then "call" else "call-extern"
            | .prim g _ => s!"prim {g}"
            | .op (.clo o@(.call _)) _ => s!"prim {o.ext.name}"
            | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => catchall% ekind e
          why := bump why (k ++ (if es.isEmpty then " no-edge" else if anySrc then " src-any" else " src-typed") ++ s!" -> {ltyName (T x)}")
      | .jp _ ps => for q in ps do if q.2.lay.holds && hasPlaces q.2.ty && !hasPlaces (T q.1) then why := bump why "jparam"
      | .jmp .. | .ret _ => pure ()
  let flows (tag : String) (c : Cx) (vs : Array Viol) : Array String := vs.filterMap fun v =>
    if detail v.key.1 then
      let cur : LTy := match v.key with
        | (f, some x) => ((c.vars[(f, x)]?).map (·.ty)).getD .any
        | (f, none) => ((c.decls[f]?).map (·.ret.ty)).getD .any
      some s!"{tag}\t{stage}\t{v.key.1}\t{match v.key.2 with | some x => toString x | none => "ret"}\t{v.clause}\t{v.kind}\t{ltyName cur}\t{ltyName (v.fix cur)}\t{ltyName v.src}"
    else none
  out := out ++ flows "types-flow-recorded" c1 v1 ++ flows "types-flow-inferred" ci vi
  let mut cnt : HashMap String Nat := {}
  for v in vi do cnt := bump cnt s!"{v.clause}\t{v.kind}"
  let mut rcnt : HashMap String Nat := {}
  for v in v1 do rcnt := bump rcnt s!"{v.clause}\t{if v.src == .any then "from-any" else "typed"}"
  let mut lcnt : HashMap String Nat := {}
  for v in vi do
    if v.clause == "lays" || v.clause == "ret-lays" then
      let tl : Option TL := match v.key with
        | (f, some x) => ci.vars[(f, x)]?
        | (f, none) => (ci.decls[f]?).map fun (gd : Decl) => gd.ret
      if let some tl := tl then lcnt := bump lcnt s!"{ltyName tl.ty} @ {layName tl.lay}"
  let srt (m : HashMap String Nat) : List (String × Nat) := m.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)
  let head := s!"types\t{stage}\tbinders\t{binders}\theap\t{heap}\tany-recorded\t{any0}\tany-closed\t{any1}\tplaces-recorded\t{places0}\tplaces-closed\t{places1}\tlost\t{lost}\tlost-elab\t{lostBy ci}\tlost-rec\t{lostBy cr}\tgained\t{gained}\tcoarser\t{coarser}\tfiner\t{finer}\tviolations-recorded\t{v1.size}\tviolations-inferred\t{vi.size}\tlays-strict\t{lays0}\tweakened\t{changed}\topen\t{opn}\tdata\t{P.ldata.length}\tinsts\t{(P.types.filterMap (·.place)).length}\tflags\t{flags}\tmarks\t{marks}"
  return #[head] ++ ((srt cnt).map fun p => s!"types-viol\t{stage}\t{p.1}\t{p.2}").toArray ++ (((srt lcnt).take 12).map fun p => s!"types-lays\t{stage}\t{p.1}\t{p.2}").toArray ++ (((srt why).take 24).map fun p => s!"types-lost\t{stage}\t{p.1}\t{p.2}").toArray ++ (((srt byFn).take 6).map fun p => s!"types-lost-fn\t{stage}\t{p.1}\t{p.2}").toArray ++ (((srt ocnt).take 24).map fun p => s!"types-open\t{stage}\t{p.1}\t{p.2}").toArray ++ ((srt rcnt).map fun p => s!"types-viol-recorded\t{stage}\t{p.1}\t{p.2}").toArray ++ out

end Hpl.Place
