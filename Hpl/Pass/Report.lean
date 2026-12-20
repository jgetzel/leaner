module

public import Lean.Data.NameMap
import Hpl.Front.LeanWf
import Hpl.Front.Analysis
import Hpl.Front.Fresh
import Hpl.Front.PrimSym
public import Hpl.Front.Rep
import Hpl.Pass.Unbox.Analysis
public import Hpl.Pass.PassTypes
import Hpl.Front.WalkP
public import Hpl.Front.IR.Decl
import Hpl.Front.IR.Names
import Gear.Graph

public section

open Lean

namespace Hpl.Report

inductive Finding.Kind where
  | alloc | box | unbox | inc | dec | uniq | bounds | bignum | leanCall | call | reset | free | conv
  deriving BEq, DecidableEq, Inhabited

def Finding.Kind.name : Finding.Kind → String
  | .alloc => "alloc" | .box => "box" | .unbox => "unbox" | .inc => "inc" | .dec => "dec" | .uniq => "uniq"
  | .bounds => "bounds" | .bignum => "bignum" | .leanCall => "lean-call" | .call => "call" | .reset => "reset"
  | .free => "free" | .conv => "conv"

def Finding.Kind.all : List Finding.Kind :=
  [.alloc, .box, .unbox, .inc, .dec, .uniq, .bounds, .bignum, .leanCall, .call, .reset, .free, .conv]

inductive Finding.Where where
  | straight | iter | exit
  deriving BEq, DecidableEq, Inhabited

def Finding.Where.name : Finding.Where → String
  | .straight => "-" | .iter => "iter" | .exit => "exit"

def aopUnchecked (op : AOp) (el : Ty) : Bool :=
  (op.twins .arr).unchecked || (op matches .append && el.elemPlace.supports .append)

def uncheckedTarget? (d : Decl) (x : Var) (op : AOp) (el : Ty) (args : List Operand) : Option Var := do
  guard (aopUnchecked op el)
  let y ← op.target? args
  guard ((d.writes.at? x (.op (.arr op el) args)).any (·.target == y.var))
  return y.var

def cEntry (e : ExtFn) : String :=
  match e.kind with
  | .standard c | .inline c | .lean c | .hpl c .. | .const c _ | .static c .. | .cffi c .. => c

private def reaches (f : Name) (jps : Std.HashMap JoinId Bool) (c : Code) : Bool :=
  let A : Analysis (Analysis.T Id Bool) Unit Bool Bool := {
    node := fun _ _ fc => match fc with
      | .let x _ _ (.call g _) (.ret y, _) => return x == y && g == f
      | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => k ()
      | .cases _ alts dflt => do
        for a in alts do if ← a.2.2 () then return true
        match dflt with
        | some (_, a) => a ()
        | none => return false
      | .ret _ | .unreachable | .jp .. | .jmp .. => return false
    jump := fun _ _ _ e => pure (e, e.getD false)
    jp := Analysis.back fun _ b => b }
  (A.run () c).run' jps

private def tyName (t : Ty) : String := match t with
  | .struct .. | .arr _ | .adt _ | .sum _ => (t.show.replace " " "_")
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => (toString (repr t)).replace "Hpl.Ty." ""

def boxAllocs : Ty → Bool
  | .u64 | .usize | .f64 | .f32 | .struct .. | .arr _ | .adt _ => true
  | .bool | .u8 | .u16 | .u32 | .obj | .int | .sum .. | .u128 => false

private def complexity : Rep.Cost → String
  | .bounded => "O(1)"
  | .walk => "O(n)"
  | .unknown => "unknown"
  | .build => "build"

inductive Origin where
  | param | jpParam | proj | ctor | pap | apply | lit | copy | field | aop | op | other | unknown
  | call (g : Name) (nullary : Bool)
  | prim (g : Name) (nullary : Bool)
  | conv (kind : Conv.Kind)

private def Origin.text : Origin → String
  | .param => "param" | .jpParam => "jp-param" | .proj => "proj" | .ctor => "ctor"
  | .pap => "pap" | .apply => "apply" | .lit => "lit" | .copy => "copy" | .field => "field"
  | .aop => "aop" | .op => "op" | .other => "other" | .unknown => "unknown"
  | .call g _ => s!"call:{g}" | .prim g _ => s!"prim:{g}"
  | .conv k => match k with
    | .box => "box" | .unbox => "unbox" | .natBox => "natBox" | .natSmall => "natSmall"
    | .reshape => "reshape" | .rebox | .retag => "other"

private def origins (d : Decl) : Std.HashMap Var Origin :=
  let ps := d.params.foldl (fun m pa => m.insert pa.1 .param) ({} : Std.HashMap Var Origin)
  d.body.fold (fun m c => match c with
    | .let x t _ e _ =>
      let o : Origin := match e with
        | .call g xs => .call g xs.isEmpty | .prim g xs => .prim g xs.isEmpty | .proj .. => .proj
        | .conv cv _ => .conv (cv.kind t.key) | .ctor .. => .ctor | .pap .. => .pap
        | .ap .. => .apply | .lit _ => .lit | .var _ => .copy | .field .. => .field
        | .op (.arr ..) _ => .aop | .op o _ => (o.name?.map (.prim · false)).getD .op
        | .arith .. | .natCmp .. | .mk .. | .vmk .. | .vfield .. | .reset .. | .reuse .. | .wide .. => .other
      m.insert x o
    | .jp _ params _ _ _ => params.foldl (fun m pa => m.insert pa.1 .jpParam) m
    | _ => catchall% m) ps

private def binderText (x : Var) (name : Option Name) (origin : String) : String :=
  let nm := match name with | some n => s!" name={n}" | none => ""
  s!"var=x{x}{nm} origin={origin}"

private def varInfo (names : Std.HashMap Var Name) (os : Std.HashMap Var Origin) (x : Var) : String :=
  binderText x names[x]? (os.getD x .unknown).text

inductive Use where
  | call (g : Name)
  | closure (g : Name)
  | ctor | apply | result | unknown

private def Use.text : Use → String
  | .call g => toString g | .closure g => s!"closure:{g}"
  | .ctor => "ctor" | .apply => "closure-call" | .result => "result" | .unknown => "unknown"

inductive Crossing where
  | box (dst : Use)
  | unbox (src : Origin)

structure Conversion where
  site : Var
  name : Option Name
  ty : Ty
  cost : Rep.Cost
  crossing : Crossing

def Conversion.dir (c : Conversion) : Unbox.Dir := match c.crossing with
  | .box _ => .box
  | .unbox _ => .unbox

def Conversion.openPeer? (c : Conversion) : Option Name := match c.crossing with
  | .box (.call g) | .box (.closure g) | .unbox (.prim g _) => some g
  | .box _ | .unbox _ => none

private def Conversion.detail (c : Conversion) : String :=
  let peer := match c.crossing with
    | .box u => s!"for={u.text}"
    | .unbox o => s!"from={o.text}"
  s!"{c.dir.text} {tyName c.ty} {complexity c.cost} {peer} {binderText c.site c.name c.dir.text}"

inductive Event where
  | alloc (detail : String)
  | box (detail : String)
  | unbox (detail : String)
  | inc (detail : String)
  | dec (detail : String)
  | uniq (detail : String)
  | bounds (detail : String)
  | bignum (detail : String)
  | leanCall (g : Name) (sym : String)
  | apply (arity : Nat)
  | call (g : Name) (guardIdx : Option Nat := none)
  | reset (detail : String)
  | free (detail : String)
  | conv (c : Conversion)
  deriving Inhabited

def Event.tag : Event → Finding.Kind
  | .alloc _ => .alloc | .box _ => .box | .unbox _ => .unbox | .inc _ => .inc | .dec _ => .dec
  | .uniq _ => .uniq | .bounds _ => .bounds | .bignum _ => .bignum | .leanCall .. | .apply _ => .leanCall
  | .call .. => .call | .reset _ => .reset | .free _ => .free | .conv _ => .conv

def Event.detail : Event → String
  | .alloc s | .box s | .unbox s | .inc s | .dec s | .uniq s | .bounds s | .bignum s | .reset s | .free s => s
  | .leanCall g sym => s!"{g} sym={sym}"
  | .apply n => s!"apply args={n}"
  | .call g none => toString g
  | .call g (some i) => s!"{g} guard={i}"
  | .conv c => c.detail

def Event.callee? : Event → Option Name
  | .call g _ | .leanCall g _ => some g
  | _ => none

structure Finding where
  fn : Name
  site : String
  event : Event
  loc : Finding.Where
  node : Nat
  code : Code
  alloc : Bool := false
  src : Option Src := none
  deriving Inhabited

def Finding.tag (f : Finding) : Finding.Kind := f.event.tag

def Finding.detail (f : Finding) : String := f.event.detail

def Finding.kind (f : Finding) : String := f.tag.name

def Finding.where_ (f : Finding) : String := f.loc.name

private def isConv : Ty → Bool
  | .arr _ | .adt _ | .struct .. => true
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .sum .. | .u128 => false

private def heldRefs : Ty → Bool
  | .obj | .int | .sum _ => true
  | .struct _ { fields := fs, .. } => fs.any fun q => heldRefs q.2
  | .arr _ | .adt _ | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => false

private def convInc (t : Ty) : List (Event × Bool) :=
  if heldRefs t then [(.inc s!"copying conversion of {tyName t}", false)] else []

private def firstUse (x : Var) (c : Code) : Use :=
  (c.find? fun
    | .let _ _ _ e _ =>
      match e with
        | .call g xs | .prim g xs => if xs.any (·.var == x) then some (Use.call g) else none
        | .ctor _ _ _ _ fs => if fs.any (·.2.var == x) then some .ctor else none
        | .pap g _ _ xs => if xs.any (·.var == x) then some (.closure g) else none
        | .ap f xs => if f.var == x || xs.any (·.var == x) then some .apply else none
        | .lit .. | .var .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => none
        | .op o xs => if xs.any (·.var == x) then o.name?.map Use.call else none
    | .ret y => if y.var == x then some .result else none
    | _ => catchall% none).getD .unknown

structure Prog where
  p : Program
  slow : Std.HashSet Name
  exts : Std.HashMap Name ExtFn
  shaped : Thunk (Std.HashSet Ty.Key)

def Prog.of (p : Program) : Prog :=
  let ss := p.decls.filter (·.isSlow)
  { p, slow := ss.foldl (·.insert ·.name) {}
    shaped := Ty.leanShaped p.adtMap
    exts := p.extMap }

def Prog.cost (P : Prog) (cv : Conv) : Rep.Cost :=
  Rep.conversionCost P.p.adtMap P.shaped.get cv

structure Cx where
  P : Prog
  d : Decl
  names : Std.HashMap Var Name
  slowJps : Std.HashMap JoinId Name
  jpCalls : Std.HashSet (Var × Name × List Var)

def Cx.of (P : Prog) (d : Decl) : Cx :=
  let jps : List (JoinId × Var × Name × List Var) := d.body.collect fun
    | .jp j [] _ (.let x _ _ (.call g xs) (.ret _)) _ => [(j, x, g, xs.map (·.var))]
    | _ => catchall% []
  { P, d, names := d.names.foldl (fun m (x, n) => if m.contains x then m else m.insert x n) {}
    slowJps := jps.foldl (fun m (j, _, g, _) => if P.slow.contains g && !m.contains j then m.insert j g else m) {}
    jpCalls := jps.foldl (fun s (_, x, g, xs) => s.insert (x, g, xs)) {} }

private def symbolKinds (write : Option Decl.Write) (g : Name) (ce : String) (standard : Bool) (ps : List ExtParam)
    (xs : List Operand) : List (Event × Bool) :=
  match Prim.bySym? ce with
  | none => []
  | some r =>
    let skip := standard && r.twins.unchecked && (ExtParam.actualArgs xs ps).head?.any fun a => write.any (·.target == a.var)
    (if r.report.contains .uniq && !skip then [(.uniq s!"{g} c={ce}", false)] else []) ++
    (if r.report.contains .bounds then [(.bounds s!"{g} c={ce}", false)] else []) ++
    (if r.report.contains .bignum then [(.bignum s!"{g} c={ce}", false)] else [])

private def opKinds (write : Option Decl.Write) (o : HplOp) (xs : List Operand) : List (Event × Bool) :=
  match o.standard?, o.sig? with
  | some ce, some s => symbolKinds write s.name ce true s.params xs
  | _, _ => []

private def extKinds (p : Program) (write : Option Decl.Write) (g : Name) (e : ExtFn) (xs : List Operand) : List (Event × Bool) :=
  let ce := cEntry e
  if isCopy (p.passName g) || (spineCopy? (p.passName g)).any (·.1) then [(.uniq s!"{g} copy", false)] else
  if let some c := Prim.native? g then
    if g == `LeanerPar.getRow then [(.alloc s!"{g} c={c}", true)] else [(.uniq s!"{g} c={c}", false)] else
  match e.kind with
  | .lean _ => [(.leanCall g ce, false)]
  | .hpl .. => [(.call g, false)]
  | .const .. => []
  | .cffi _ _ _ (.inplace _) _ => [(.uniq s!"{g} c={ce}", false)]
  | .cffi .. => []
  | .standard .. | .inline .. | .static .. => symbolKinds write g ce (e.kind matches .standard _) e.params xs

def nodeSites (cx : Cx) (os : Std.HashMap Var Origin) : Code → List (Event × Bool)
  | .inc x n _ => [(.inc s!"n={n} {varInfo cx.names os x}", false)]
  | .dec x _ => if cx.d.releases.isExclusive x then [(.free (varInfo cx.names os x), false)] else [(.dec (varInfo cx.names os x), false)]
  | .let x ty _ e k =>
    let tail := match k with | .ret y => y.var == x | _ => false
    match e with
    | .ctor cidx size usize ssize _ =>
      if size != 0 || usize != 0 || ssize != 0 then
        [(.alloc s!"ctor={cidx} objs={size} usize={usize} scalar-bytes={ssize} ty={tyName ty.lay}", true)] else []
    | .pap _ sym arity xs => [(.alloc s!"closure={sym} arity={arity} fixed={xs.length}", true)]
    | .ap _ xs => [(.apply xs.length, false)]
    | .conv cv y => match cv.kind ty.key with
      | .box =>
        let t := cv.held
        let cost := cx.P.cost cv
        (if isConv t || cost == .walk then [(.conv ⟨x, cx.names[x]?, t, cost, .box (firstUse x k)⟩, true)] else [(.box s!"{tyName t}{if boxAllocs t then " allocates" else ""}", boxAllocs t)]) ++
          (if cv.mode matches .copy then convInc t else [])
      | .unbox =>
        let t := cv.held
        let cost := cx.P.cost cv
        (if isConv t || cost == .walk then [(.conv ⟨x, cx.names[x]?, t, cost, .unbox (os.getD y.var .unknown)⟩, cost == .walk || (t matches .arr _ | .adt _))] else [(.unbox s!"{tyName t}{if t matches .arr _ | .adt _ then " allocates" else ""}", t matches .arr _ | .adt _)]) ++
          convInc t
      | .rebox =>
        let u := cx.d.resets.contains x
        [(.box s!"{tyName cv.held} reuse{if u then "=unique" else ""}", !u)]
      | .natSmall | .natBox | .retag | .reshape => []
    | .op (.arr op el) args =>
      let n := s!"{repr op}".replace "Hpl.AOp." ""
      (if op matches .replicate | .mkEmpty | .extract then [(.alloc s!"array {n} elem={tyName el}", true)] else []) ++
      (if op.writes && (uncheckedTarget? cx.d x op el args).isNone then [(.uniq s!"array {n}", false)] else []) ++
      (if op matches .get! | .set! then [(.bounds s!"array {n}", false)] else [])
    | .reuse tok cidx size usize ssize _ _ =>
      let u := cx.d.resets.contains tok
      [(.alloc s!"ctor={cidx} objs={size} usize={usize} scalar-bytes={ssize} ty={tyName ty.lay} reuse{if u then "=unique" else ""}", !u)]
    | .reset n _ mv => if cx.d.resets.contains x then [] else [(.reset s!"objs={n} moved={mv.length}", false)]
    | .call g xs => if tail && g == cx.d.name || (cx.P.slow.contains g && cx.jpCalls.contains (x, g, xs.map (·.var))) then [] else [(.call g, false)]
    | .op (.drop (.free _)) xs => (xs.head?.map fun y => (.free (varInfo cx.names os y.var), false)).toList
    | .op (.cat o) _ =>
      let detail := s!"{o.sig.name} c={o.sym} leaves={o.leaves.length}"
      [(if o.own then .uniq detail else .alloc detail, !o.own)]
    | .op (.excl o) xs => match o with
      | .ensure false => [(.uniq s!"{o.name} copy", false)]
      | .take op true => [(.uniq s!"{o.name} c={(op.sym? .arr).getD ""} take", false)]
      | .uswap => opKinds (cx.d.writes.at? x e) (.excl o) xs
      | .test | .ensure true | .write _ | .take _ false | .spare _ => []
    | .op (.clo o) xs => extKinds cx.P.p (cx.d.writes.at? x e) o.sig.name o.ext xs
    | .prim g xs =>
      match cx.P.exts[g]? with
      | none => []
      | some ext => extKinds cx.P.p (cx.d.writes.at? x e) g ext xs
    | .lit .. | .var .. | .proj .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .wide .. => []
    | .op o xs => catchall% opKinds (cx.d.writes.at? x e) o xs
  | .jmp j [] => match cx.slowJps[j]? with | some g => [(.call g, false)] | none => []
  | .jmp .. | .jp .. | .cases .. | .ret .. | .unreachable => []

def nodeKinds (cx : Cx) (os : Std.HashMap Var Origin) (c : Code) : List (String × String × Bool) :=
  (nodeSites cx os c).map fun (e, a) => (e.tag.name, e.detail, a)

private def targetAt (xs : List Operand) (ps : List ExtParam) (i : Nat := 0) : Option Var :=
  (ExtParam.actualArgs xs ps)[i]?.map (·.var)

def uniqTarget (P : Prog) : Code → Option Var
  | .let _ _ _ (.op (.arr op _) xs) _ => (op.target? xs).map (·.var)
  | .let _ _ _ (.prim g xs) _ => do
      let e ← P.exts[g]?
      targetAt xs e.params (match e.kind with | .cffi _ _ _ (.inplace i) _ => i | _ => 0)
  | .let _ _ _ (.lit ..) _ | .let _ _ _ (.var ..) _ | .let _ _ _ (.call ..) _ | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.proj ..) _ | .let _ _ _ (.conv ..) _ | .let _ _ _ (.pap ..) _ | .let _ _ _ (.ap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk ..) _ | .let _ _ _ (.field ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _ | .let _ _ _ (.wide ..) _ | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable | .inc .. | .dec .. => none
  | .let _ _ _ (.op o xs) _ => o.sig?.bind fun s => targetAt xs s.params

private def walk (cx : Cx) (os : Std.HashMap Var Origin) (ss : Std.HashMap Var Src) (isLoop : Bool) (jps : Std.HashMap JoinId Bool)
    (incs : List (Var × String) := []) (c : Code) : StateM (Array Finding × Nat) Unit :=
  Code.walkP (ρ := Std.HashMap JoinId Bool × List (Var × String)) (fun (jps, incs) c fc => do
  let d := cx.d
  let tag (k : Code) : Finding.Where := if !isLoop then .straight else if reaches d.name jps k then .iter else .exit
  let next : Option Code := match c with | .let _ _ _ _ k | .inc _ _ k | .dec _ k => some k | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable => none
  let node := (← get).2
  let sites := nodeSites cx os c
  for (event, alloc) in sites do
    let fs := (← get).1
    let event := match event with
      | .call g _ =>
        if cx.P.slow.contains g then .call g (some (fs.filter fun f => f.event.callee? == some g && f.tag == .call).size)
        else event
      | .uniq detail =>
        match uniqTarget cx.P c with
        | some x =>
          let shared := match incs.lookup x with | some s => s!" shared-by={s}" | none => ""
          .uniq s!"{detail} {varInfo cx.names os x}{shared}"
        | none => event
      | _ => event
    modify fun (fs, n) => (fs.push
      { fn := d.name, site := s!"{d.name}#{fs.size}", event, alloc, loc := tag (next.getD c),
        node, code := c, src := match c with | .let x .. => ss[x]? | _ => none }, n)
  modify fun (fs, n) => (fs, match c with
    | .let .. | .cases .. | .jmp .. | .ret _ | .jp .. => n + 1
    | .inc .. | .dec .. | .unreachable => n)
  let incs' ← match c with
    | .inc x _ _ => do
      let fs := (← get).1
      pure ((x, s!"{d.name}#{fs.size - sites.length}") :: incs)
    | _ => pure incs
  match fc with
  | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => k (jps, incs')
  | .jp j _ _ (body0, body) (_, k) => do
    body (jps, incs')
    k (jps.insert j (reaches d.name jps body0), incs')
  | .cases _ alts dflt => do
    for pa in alts do pa.2.2 (jps, incs')
    if let some (_, a) := dflt then a (jps, incs')
  | .jmp .. | .ret .. | .unreachable => pure ()) (jps, incs) c

abbrev Range := Array Nat × Array Nat

private def nodeVec (cx : Cx) (c : Code) : Array Nat :=
  let ns := nodeSites cx {} c
  (Finding.Kind.all.map fun k => (ns.filter (·.1.tag == k)).length).toArray.push (ns.filter (·.2)).length

def pathsWith (vec : Code → Array Nat) (d : Decl) (jps : Std.HashMap JoinId (Option Range)) (c : Code) : Option Range :=
  let A : Analysis (Analysis.T Id (Option Range)) Unit (Option Range) (Option Range) := {
    node := fun _ c fc => match fc with
      | .let x _ _ (.call g _) (.ret y, _) =>
        return if x == y && g == d.name then some (vec c |>.map (fun _ => 0), vec c |>.map (fun _ => 0)) else none
      | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => do
        return (← k ()).map fun pa =>
          let v := vec c
          (Array.zipWith (· + ·) pa.1 v, Array.zipWith (· + ·) pa.2 v)
      | .cases _ alts dflt => do
        let rs ← (alts.map (·.2.2) ++ dflt.toList.map (·.2)).filterMapM (· ())
        return match rs with
          | [] => none
          | r :: rest => some (rest.foldl (fun pa1 pa2 => (Array.zipWith min pa1.1 pa2.1, Array.zipWith max pa1.2 pa2.2)) r)
      | .ret .. | .unreachable | .jp .. | .jmp .. => return none
    jump := fun _ _ _ e => pure (e, e.getD none)
    jp := Analysis.back fun _ b => b }
  (A.run () c).run' jps

private def paths (cx : Cx) (jps : Std.HashMap JoinId (Option Range)) : Code → Option Range := pathsWith (nodeVec cx) cx.d jps

def isLoopDecl (d : Decl) : Bool := reaches d.name {} d.body

def bakedRead (d : Decl) : Bool := d.baked.isSome && d.computedOnce && d.formals.isEmpty && d.ret.lay == .obj

def findingsOf (P : Prog) (d : Decl) : Array Finding :=
  if bakedRead d then #[] else
  ((walk (Cx.of P d) (origins d) (d.srcs.foldl (fun m (x, s) => m.insert x s) {}) (isLoopDecl d) {} [] d.body).run (#[], 1)).2.1

def findings (p : Program) : Array (Decl × Bool × Array Finding) :=
  let P := Prog.of p
  p.decls.toArray.map fun d => (d, isLoopDecl d, findingsOf P d)

private def count (fs : Array Finding) (k : Finding.Kind) : Nat := (fs.filter (·.tag == k)).size

private def summaryFields (fs : Array Finding) : String :=
  " ".intercalate ((Finding.Kind.all.map fun k => s!"{k.name}={count fs k}") ++ [s!"heap-allocs={(fs.filter (·.alloc)).size}"])

private def srcCands : Name → List Name
  | .anonymous => [.anonymous]
  | n@(.str p _) | n@(.num p _) => n :: srcCands p

structure Ranges (α : Type := Nat) where
  order : Array Name := #[]
  data : Std.HashMap Name α := {}
  deriving Inhabited

def Ranges.declOf? (r : Ranges α) (n : Name) : Option (Name × α) := Id.run do
  for m in srcCands n do
    if let some d := r.data[m]? then return some (m, d)
  for c in Prim.atHosts n do
    for q in r.order do
      if q.isStr && q.getString! == c then
        if let some d := r.data[q]? then return some (q, d)
  return none

def Ranges.position (r : Ranges Nat) (file : String) (n : Name) : String :=
  match r.declOf? n with
  | some (_, l) => s!"{file}:{l}"
  | none => s!"{file}:?"

def ctorKey (induct : Name) (cidx : Nat) : Name := .num (.str induct "_hpl_ctor") cidx

def srcName (n : Name) : Name :=
  let n := (n.components.takeWhile fun c => !(c.isStr && c.getString!.startsWith "_")).foldl (· ++ ·) .anonymous
  match n.getPrefix.toString, n.components.getLast?.map (·.toString) with
  | "Nat", some op | "Int", some op | "Float", some op | "UInt8", some op | "UInt16", some op | "UInt32", some op
  | "UInt64", some op | "USize", some op =>
    match op with
    | "add" => `HAdd.hAdd | "sub" => `HSub.hSub | "mul" => `HMul.hMul | "div" => `HDiv.hDiv | "mod" => `HMod.hMod | _ => n
  | "String", some "append" | "Array", some "append" | "List", some "append" => `HAppend.hAppend
  | _, _ => n

def scopeOf (p : Program) (roots : Array Name) : Option (Array Name) :=
  if roots.isEmpty then none else
  let refs (c : Code) : List Name := c.collect fun
    | .let _ _ _ (.call g _) _ => [g]
    | .let _ _ _ e _ => e.closFns
    | _ => catchall% []
  let g : Gear.Graph Name := p.decls.foldl (fun g d => g.insert d.name (refs d.body)) {}
  some ((Gear.Graph.reach g roots.toList).toArray.qsort Name.quickLt)

def inScope (scope : Option NameSet) (n : Name) : Bool :=
  match scope with
  | none => true
  | some s => go s n
where
  go (s : NameSet) : Name → Bool
    | .anonymous => false
    | n@(.str p c) => s.contains n || (c.startsWith "_" && go s p)
    | n@(.num p _) => s.contains n || go s p

def shortName (n : Name) : String :=
  let cs := n.components.map (·.toString)
  let cs := if cs.head? == some "_private" then (cs.dropWhile (· != "0")).drop 1 else cs
  match cs.reverse.findIdx? (· == Prim.atTag) with
  | none => ".".intercalate cs
  | some i =>
    let k := cs.length - 1 - i
    let after := cs.drop (k + 1)
    let host := after.takeWhile (!·.startsWith "_")
    let head := (cs.take k).getLast?.getD ""
    ".".intercalate (host ++ [head] ++ after.drop host.length)

def sitePos (file dpos : String) (f : Finding) : String :=
  match f.src with | some s => s!"{file}:{s.line}:{s.col}" | none => dpos

private def Conversion.reason (p : Program) (c : Conversion) : String :=
  let callee (g : Name) :=
    match p.ext? g with
    | some e => match e.kind with | .hpl .. => "hpl-call" | _ => "lean-abi-call"
    | none => if (p.decl? g).isSome || p.flats.any (·.ext.name == g) then "hpl-call" else "lean-abi-call"
  match c.crossing with
  | .box (.call g) | .unbox (.call g _) | .unbox (.prim g _) => callee g
  | .box .apply | .box (.closure _) | .unbox .apply => "closure"
  | .box .ctor => "ctor"
  | .box .result => "result"
  | .box .unknown => "other"
  | .unbox .param | .unbox .jpParam => "param"
  | .unbox o => o.text

private def Conversion.work (p : Program) (c : Conversion) : String :=
  let classify (g : Name) (nullary : Bool) :=
    let f := ((p.decl? g).map (·.origin)).getD g
    if Unbox.emptyRes f then "empty"
    else if nullary then "const"
    else if Unbox.linArg f || Unbox.linRes f then "linear"
    else "whole"
  match c.crossing with
  | .box (.call g) => classify g false
  | .unbox (.call g b) | .unbox (.prim g b) => classify g b
  | .box _ | .unbox _ => "whole"

private def convInLoops (p : Program) : Array (Decl × Finding × Conversion × String) := Id.run do
  let fss := findings p
  let mut ctx : Std.HashMap Name String := {}
  let mut changed := true
  while changed do
    changed := false
    for (d, _, fs) in fss do
      if d.computedOnce then continue
      for f in fs do
        if f.loc == .iter || ctx.contains d.name then
          if let some g := f.event.callee? then
            if !ctx.contains g && (p.decl? g).isSome then
              ctx := ctx.insert g (shortName d.name)
              changed := true
  let mut out := #[]
  for (d, _, fs) in fss do
    if d.computedOnce then continue
    for f in fs do
      let .conv c := f.event | continue
      if c.cost == .walk then
        if f.loc == .iter then out := out.push (d, f, c, "self")
        else if let some via := ctx.get? d.name then out := out.push (d, f, c, via)
  return out

def convLoopLines (file : String) (posOf : Name → String) (p : Program) (json : Bool) (shows : Name → Bool := fun _ => true) : Array String := Id.run do
  let mut out := #[]
  for (d, f, c, via) in convInLoops p do
    unless shows d.name do continue
    let pos := sitePos file (posOf d.name) f
    let dir := c.dir.text
    let ty := tyName c.ty
    let reason := c.reason p
    out := out.push <|
      if json then (Json.mkObj [("record", "conv-loop"), ("pos", pos), ("fn", d.name.toString), ("short", shortName d.name), ("site", f.site),
        ("dir", dir), ("type", ty), ("reason", reason), ("cost", c.work p), ("via", via), ("detail", f.detail)]).compress
      else s!"{pos} conv-loop {d.name} site={f.site} dir={dir} type={ty} reason={reason} cost={c.work p} via={via}"
  return out

private def projectedArgs (d : Decl) : Std.HashMap Var (Nat × Nat) :=
  let params := d.formals.zipIdx.foldl (fun m (p, i) => m.insert p.x i) ({} : Std.HashMap Var Nat)
  d.body.fold (fun m c => match c with
    | .let x _ false (.proj (.obj i) y) _ =>
      match params[y.var]? with
      | some p => if y.cast.isNone then m.insert x (p, i) else m
      | none => m
    | _ => catchall% m) {}

private def argumentFields (ps : Thunk (Std.HashMap Var (Nat × Nat))) (f : Finding) : List (String × Json) := Id.run do
  let .let _ _ _ e _ := f.code | return []
  let args ← match e with
    | .call _ xs | .prim _ xs | .ap _ xs => pure xs
    | _ => catchall% return []
  let fields := args.map fun a => if a.cast.isSome then none else ps.get[a.var]?
  unless fields.any Option.isSome do return []
  return [("arg_fields", .arr (fields.toArray.map fun
    | some (p, i) => .mkObj [("param", .num p), ("object_slot", .num i)]
    | none => .null))]

def render (file : String) (posOf : Name → String) (only : List String) (p : Program) (json : Bool) (shows : Name → Bool := fun _ => true) : Array String := Id.run do
  let mut out := #[]
  let mut opos : Std.HashMap Name String := {}
  for d in p.decls do
    for (_, s) in d.srcs do
      unless opos.contains s.fn do opos := opos.insert s.fn (posOf s.fn)
  if only.contains "conv-loop" then out := out ++ convLoopLines file posOf p json shows
  let P := Prog.of p
  for (d, l, fs) in findings p do
    if only == ["conv-loop"] then break
    unless shows d.name do continue
    let pos := posOf d.name
    let short := shortName d.name
    let ln (rec : String) (fields : List (String × Json)) : String :=
      if json then (Json.mkObj ([("record", Json.str rec), ("pos", Json.str pos), ("fn", Json.str d.name.toString), ("short", Json.str short)] ++ fields)).compress
      else s!"{pos} {rec} {d.name}"
    let sh := if short == d.name.toString then "" else s!" short={short}"
    let keep (k : String) := only.isEmpty || only.contains k
    let projected : Thunk _ := projectedArgs d
    for f in fs do
      if keep "site" then
       out := out.push <|
        if json then (Json.mkObj (([("record", "site"), ("pos", sitePos file pos f), ("fn", d.name.toString), ("site", f.site),
          ("short", short), ("kind", f.kind), ("where", f.where_), ("detail", f.detail), ("heap_alloc", f.alloc),
          ("pos_kind", if f.src.isSome then "expr" else "decl")] : List (String × Json)) ++ argumentFields projected f ++ (f.src.map fun s => [("origin_fn", Json.str (shortName s.fn)), ("origin_pos", Json.str (opos.getD s.fn s!"{file}:?"))]).getD [])).compress
        else s!"{sitePos file pos f} site {f.site} {f.kind} {f.where_}{if f.detail.isEmpty then "" else " " ++ f.detail}{(f.src.map (s!" origin-fn={shortName ·.fn}")).getD ""}"
    let counts (fs : Array Finding) : List (String × Json) :=
      (Finding.Kind.all.map fun k => (k.name, Json.num (count fs k))) ++ [("heap-allocs", Json.num (fs.filter (·.alloc)).size)]
    if keep "fn" then
     out := out.push <|
      if json then ln "fn" ([("loop", Json.bool l)] ++ counts fs)
      else s!"{ln "fn" []}{sh} loop={l} {summaryFields fs}"
    if keep "mode" && (d.hasModes || !d.rmode.isDefault || d.noAlloc) then
      out := out.push <|
        if json then ln "mode" [("params", Json.mkObj (d.pmodes.map fun (x, m) => (s!"x_{x}", Json.str m.show))),
          ("ret", Json.str d.rmode.show), ("no_alloc", Json.bool d.noAlloc)]
        else s!"{ln "mode" []} params={",".intercalate (d.pmodes.map fun (x, m) => s!"x_{x}:{m.show}")} ret={d.rmode.show} no_alloc={d.noAlloc}"
    if l && keep "loop" then
      let some (lo, hi) := paths (Cx.of P d) {} d.body | pure ()
      let names := Finding.Kind.all.map (·.name) ++ ["heap-allocs"]
      let rng := fun (i : Nat) => if lo[i]! == hi[i]! then s!"{lo[i]!}" else s!"{lo[i]!}..{hi[i]!}"
      out := out.push <|
        if json then ln "loop" [("kind", Json.str "self-tail"), ("min", Json.mkObj ((names.zip lo.toList).map fun (n, x) => (n, Json.num x))),
          ("max", Json.mkObj ((names.zip hi.toList).map fun (n, x) => (n, Json.num x)))]
        else s!"{ln "loop" []}{sh} self-tail per-iteration {" ".intercalate ((List.range names.length).map fun i => s!"{names[i]!}={rng i}")}"
  return out

end Hpl.Report
