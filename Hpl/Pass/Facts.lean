module

import Hpl.Front.CodeKit
import Hpl.Front.Fresh
public import Hpl.Front.Analysis
import Hpl.Spec.Simd
import Std.Data.HashMap.AdditionalOperations
import Gear.Dedup
import Gear.Graph
public import Hpl.Front.CodeKit
public import Hpl.Pass.Narrow.Spec
public import Hpl.Pass.Prune
import Hpl.Front.PrimSym
import Hpl.Pass.Narrow.Range
import Hpl.Pass.ArrayExtent
open Gear (dedup)

public section

namespace Hpl.Check
open Std

def tabs (d : Decl) : List (String × Var) :=
  let t (n : String) (xs : List Var) := xs.map (n, ·)
  t "writes" (d.writes.rows.map Prod.fst) ++ t "targets" d.uniq ++ t "frees" d.frees ++ t "resets" d.resets ++
    t "shapes" (d.shapes.map (·.1))

structure St where
  seen : HashSet Var := {}
  env : HashMap Var Ty := {}
  order : Array Var := #[]
  errs : Array String := #[]

abbrev M := StateM St

private def err (m : String) : M Unit := modify fun s => { s with errs := s.errs.push m }

private def bind (x : Var) (t : Ty) : M Unit := do
  if (← get).seen.contains x then err s!"x_{x} is bound twice"
  modify fun s => { s with seen := s.seen.insert x, env := s.env.insert x t, order := s.order.push x }

private def inScope (m : M Unit) : M Unit := do
  let n := (← get).order.size
  m
  modify fun s => { s with env := (s.order.extract n s.order.size).foldl (·.erase ·) s.env, order := s.order.shrink n }

private def tyOf (x : Var) : M (Option Ty) := return (← get).env[x]?

structure Ctx where
  decls : HashMap Lean.Name Decl
  exts : HashMap Lean.Name ExtFn
  typed : Bool
  ret : Ty

def use (c : Ctx) (what : String) (x : Var) (t : Option Ty := none) : M Unit := do
  match ← tyOf x, t with
  | none, _ => err s!"x_{x} is used in {what} outside its binder's scope (or is never bound)"
  | some t', some t => unless !c.typed || Ty.sameRep t' t do err s!"x_{x} : {t'.show} is used as {t.show} in {what}"
  | _, _ => pure ()

def expr (c : Ctx) (x : Var) (ty : Ty) (e : Expr) : M Unit := do
  let res (t : Ty) : M Unit := unless !c.typed || Ty.sameRep t ty do err s!"x_{x} : {ty.show} is bound to a {t.show} value"
  let all (what : String) := (Expr.vars e).forM (use c what)
  match e with
  | .call f xs =>
    let some d := c.decls[f]? | err s!"x_{x} calls `{f}`, which the program does not define"
    unless d.formals.length == xs.length do err s!"x_{x} calls `{f}` with {xs.length} arguments for {d.formals.length} parameters"
    (xs.zip d.formals).forM fun (y, p) => use c s!"the call of `{f}` (x_{x})" y (some p.tl.lay)
    res d.ret.lay
  | .prim f xs =>
    let some d := c.exts[f]? | err s!"x_{x} calls the primitive `{f}`, which the program does not declare"
    if d.int || hplOwn f then all s!"`{f}`" else
    if let (true, .cffi _ _ cargs cret _) := (c.typed, d.kind) then
      let mut i := 0
      for (y, p) in xs.zip d.params do
        if p.erased then use c s!"the call of `{f}` (x_{x})" y
        else
          use c s!"the call of `{f}` (x_{x})" y (some (CArg.want p.ty cargs[i]?))
          i := i + 1
      res (cret.layout cargs ty)
    else
    let lastTy ← match (((xs.zip d.params).filter (!·.2.erased)).getLast?.map (·.1)) with | some a => tyOf a | none => pure none
    if c.typed && copyPrim f && (ty matches .arr _) && lastTy.any (Ty.sameRep · ty) then all s!"`{f}`" else
    let simdVt ← match Simd.info? f with
      | some si => if si.kind.vecRes then pure (some ty) else match si.kind.vecArgs.findSome? (xs[·]?.map (·.var)) with
        | some a => tyOf a
        | none => pure none
      | none => pure none
    let simdSt : Option Ty := match simdVt with
      | some vt@(.struct n ..) => if c.typed && Simd.vecTy? f == some n then some vt else none
      | _ => none
    if let (some vt, some si) := (simdSt, Simd.info? f) then
      ((xs.zip d.params).zipIdx).forM fun ((y, p), i) =>
        use c s!"the call of `{f}` (x_{x})" y (some (if si.kind.vecArgs.contains i then vt else p.ty))
      unless si.kind.vecRes || (d.ret == .obj && ty.leanObj) do res d.ret
    else
    (xs.zip d.params).forM fun (y, p) => do
      let asObj := p.ty == .obj && (← tyOf y).any Ty.leanObj
      use c s!"the call of `{f}` (x_{x})" y (if p.erased || asObj then none else some p.ty)
    unless d.ret == .obj && ty.leanObj do res d.ret
  | .arith op a b =>
    let t := if (← tyOf a) == some .int then Ty.int else .usize
    use c "arith" a t; use c "arith" b t
    res (if op matches .lt | .le | .eq then .bool else t)
  | .wide op ys =>
    match op, ys with
    | .const _, [] => res .u128
    | .ofWord, [y] => use c "wide" y; res .u128
    | .toWord t, [y] => use c "wide" y Ty.u128; res t
    | .lt, [a, b] | .le, [a, b] | .eq, [a, b] => use c "wide" a Ty.u128; use c "wide" b Ty.u128; res .bool
    | .add, [a, b] | .mul, [a, b] | .sub, [a, b] | .div, [a, b] | .mod, [a, b] | .shr, [a, b] | .shl, [a, b] =>
      use c "wide" a Ty.u128; use c "wide" b Ty.u128; res .u128
    | _, _ => err s!"x_{x}: wide {reprStr op} of {ys.length} arguments"
  | .conv cv y => match cv.layKind with
    | .box => use c "box" y cv.held
    | .unbox => use c "unbox" y; res cv.held
    | .natSmall => use c "natSmall" y; res cv.held
    | .natBox => use c "natBox" y Ty.usize
    | .retag => use c "retag" y cv.src; res cv.dst
    | .reshape => use c "reshape" y cv.src; res cv.dst
    | .rebox => all "its binding"
  | .var y => use c "a copy" y ty
  | .mk ys => match ty with
    | .struct _ { fields := fs, .. } =>
    unless !c.typed || fs.length == ys.length do err s!"x_{x} : {ty.show} is made of {ys.length} fields for {fs.length}"
    (ys.zip fs).forM fun (y, _, t) => use c s!"mk (x_{x})" y t
    | _ => all "mk"
  | .field i y =>
    use c "field" y
    if let some (.struct _ { fields := fs, .. }) ← tyOf y then
    if let some (_, t) := fs[i]? then res t
  | .lit (.bool _) => res .bool
  | .lit (.int t _) => res t
  | .lit (.f64 _) => res .f64
  | .lit (.f32 _) => res .f32
  | .lit (.nat _) | .lit (.erased) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .ctor .. | .proj .. | .pap .. | .ap .. | .natCmp .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. => all "its binding"
  | .op o _ => all o.what

def code (c : Ctx) (jps : HashMap JoinId (List (Var × Place.TL))) (body : Code) : M Unit := Code.walkM (fun (jps : HashMap JoinId (List (Var × Place.TL))) _ fc => match fc with
  | .let x t _ e k => do expr c x t.lay e; bind x t.lay; k jps
  | .jp j ps _ b k => do
    inScope do ps.forM (fun (x, t) => bind x t.lay); b (jps.insert j ps)
    k (jps.insert j ps)
  | .jmp j xs => do
    let some ps := jps[j]? | err s!"jump to the join point {j} outside its scope"
    unless ps.length == xs.length do err s!"jump to the join point {j} with {xs.length} arguments for {ps.length} parameters"
    (xs.zip ps).forM fun (y, _, t) => use c s!"the jump to {j}" y t.lay
  | .cases x alts d => do
    use c "cases" x
    alts.forM fun a => inScope (a.2 jps)
    if let some a := d then inScope (a jps)
  | .ret x => use c "ret" x c.ret
  | .unreachable => pure ()
  | .inc x _ k => do use c "inc" x; k jps
  | .dec x k => do use c "dec" x; k jps) jps body

def decl (c : Ctx) (prev : Option Decl) (d : Decl) : Array String :=
  let (_, st) := (do d.formals.forM (fun p => bind p.x p.tl.lay); code { c with ret := d.ret.lay } {} d.body : M Unit).run {}
  let errs := st.errs
  let errs := d.hints.toList.foldl (fun es (x, t) =>
    if d.nats.contains x then es.push s!"x_{x} is a Nat (Decl.nats) with the layout hint {t.show} (Place.TL.want, Place.TL.thint): a removed variable's entry" else es) errs
  let bd := bound d
  let errs := (dedup (tabs d)).foldl (fun es (tab, x) =>
    if bd.contains x then es else es.push s!"Decl.{tab} entry for x_{x}, which is not bound") errs
  match prev with
  | none => errs
  | some p =>
    let was := bound p
    let stale := dedup ((tabs p).filter fun (_, x) => !was.contains x && st.seen.contains x)
    if stale.isEmpty then errs else
    let now := tabs d
    stale.foldl (fun es (tab, x) =>
    if now.contains (tab, x) then
      es.push s!"x_{x} is new and takes the Decl.{tab} entry a removed variable left (fresh variables start above Decl.tabMax)"
    else es) errs

def isHint (s : Option Ty) (t : Ty) : Bool := match s with | some s => tyEq s t | none => false

def hints (p : Program) : Array (Lean.Name × String) :=
  let decls : HashMap Lean.Name Decl := p.declMap
  (p.decls.flatMap fun d =>
    let ty := tys decls (params d) d.body
    let sh (t : Option Ty) := (t.map (·.show)).getD "obj (no hint)"
    (go (ty[·]?) decls d.name d.ret.inferred {} d.body).filterMap fun (f, x, t, s, what) =>
      if !isHint s t then
        some (f, s!"in `{d.name}`, {what}: {sh s} flows to {match x with | some x => s!"x_{x}" | none => "the result"} of `{f}`, whose hint is {t.show} (HINT, an inferred hint: Unbox would read a {sh s} as a {t.show})")
      else none).toArray
where
  params (d : Decl) : HashMap Var Ty := d.params.foldl (fun m (x, t) => match t.hint with | some w => m.insert x w | none => m) {}
  tys (decls : HashMap Lean.Name Decl) (m : HashMap Var Ty) (c : Code) : HashMap Var Ty := c.fold (fun m n => match n with
    | .let x tl _ e _ =>
      let t := match e with
        | .var y => m[y.var]?
        | .call g _ => match (decls[g]?).bind (·.ret.hint) with
          | some u => some u
          | none => tl.hint
        | .lit _ | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => tl.hint
      match t with | some t => m.insert x t | none => m
    | .jp _ ps _ _ _ => ps.foldl (fun m (x, t) => match t.hint with | some w => m.insert x w | none => m) m
    | .cases .. | .inc .. | .dec .. | .jmp .. | .ret _ | .unreachable => m) m
  go (ty : Var → Option Ty) (decls : HashMap Lean.Name Decl) (f : Lean.Name) (uret : Option Ty)
      (jps : HashMap JoinId (List (Var × Place.TL))) (c : Code) : List (Lean.Name × Option Var × Ty × Option Ty × String) :=
    Code.walk (fun (jps : HashMap JoinId (List (Var × Place.TL))) _ fc => match fc with
    | .let x tl _ e k =>
      let here := match e with
        | .call g ys => match decls[g]? with
          | some dg =>
            let args := (ys.zip dg.params).zipIdx.filterMap fun ((y, z, zt), i) =>
              zt.inferred.map fun t => (g, some z, t, ty y, s!"x_{y}, argument {i} of the call of `{g}` (x_{x})")
            let res := if dg.ret.hint.isSome then [] else tl.inferred.toList.map fun t => (f, some x, t, none, s!"the result of `{g}`")
            args ++ res
          | none => []
        | _ => []
      here ++ k jps
    | .jp j ps _ b k => b (jps.insert j ps) ++ k (jps.insert j ps)
    | .jmp j ys => match jps[j]? with
      | some ps => (ys.zip ps).zipIdx.filterMap fun ((y, z, tl), i) => tl.inferred.map fun t => (f, some z, t, ty y, s!"x_{y}, argument {i} of a jump to {j}")
      | none => []
    | .cases _ alts dflt => alts.flatMap (·.2 jps) ++ (match dflt with | some c => c jps | none => [])
    | .ret y => uret.toList.map fun t => (f, none, t, ty y, s!"x_{y}, returned")
    | .inc _ _ k | .dec _ k => k jps
    | .unreachable => []) jps c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] hints.tys

attribute [irreducible] hints.go

end

def lets (c : Code) : List (Var × Place.TL × Expr) := c.letList.map fun (x, t, _, e) => (x, t, e)

section
set_option linter.unusedSimpArgs false

attribute [irreducible] lets

end

def callHints (p : Program) : Array (Lean.Name × String) :=
  let decls : HashMap Lean.Name Decl := p.declMap
  (p.decls.flatMap fun d => (lets d.body).filterMap fun (x, t, e) => match e with
    | .call g _ => match (decls[g]?).bind (·.ret.hint), t.inferred with
      | some u, some t => if tyEq t u then none else
        some (d.name, s!"in `{d.name}`, x_{x} := `{g}` …: its inferred hint {t.show} is not `{g}`'s result type {u.show} (CALLHINT: Unbox types the call by the latter, an inlined copy's join point parameter by the former)")
      | _, _ => none
    | _ => none).toArray

namespace Facts

def St.forget (s : St) (x : Var) : St :=
  { bits := s.bits, nat := s.nat.erase x, word := s.word.erase x, lower := s.lower.erase x,
    cmp := (s.cmp.erase x).filter fun _ (_, a, b, _) => a != x && b != x,
    links := (s.links.erase x).filterMap fun _ l => match l.filter (·.1 != x) with | [] => none | l => some l, ty := s.ty.erase x }

def tight (m : HashMap Var Nat) (x : Var) (b : Nat) : HashMap Var Nat :=
  m.insert x (match m[x]? with | some o => min o b | none => b)

def setO (m : HashMap Var Nat) (x : Var) : Option Nat → HashMap Var Nat
  | some b => m.insert x b
  | none => m

def St.bnd (s : St) (n : Bool) (x : Var) : Option Nat := if n then s.nat[x]? else s.word[x]?

def St.le (s : St) (n : Bool) (x : Var) (b : Nat) : St :=
  go 3 s n x b
where
  go : Nat → St → Bool → Var → Nat → St
  | 0, s, _, _, _ => s
  | f + 1, s, n, x, b =>
    if n && !(b ≤ Narrow.smallMaxOn s.bits) then s else
    let s := if n then { s with nat := tight s.nat x b } else { s with word := tight s.word x b }
    (s.links[x]?.getD []).foldl (fun s (y, d, k) => go f s (match k with | .nat => true | .word => false | .same => n) y (Int.ofNat b + d).toNat) s

private def St.relate (s : St) (a b : Var) : St :=
  { s with links := s.links.insert b ((a, 0, .same) :: s.links.getD b []) }

private def St.provesLe (s : St) (a b : Var) : Bool :=
  if s.word[a]?.any (· ≤ s.lower.getD b 0) then true else
  let small := (s.word[b]?).any (· ≤ Narrow.smallMaxOn s.bits)
  let g : Gear.Graph Var := s.links.map fun _ edges => edges.filterMap fun (v, d, k) =>
    if d ≤ 0 && (small || !(k matches .nat)) then some v else none
  (g.reach [b]).contains a

def St.learn (s : St) (x : Var) (tag : Nat) : St :=
  match s.cmp[x]? with
  | some (op, a, b, n) =>
    let s := match op, tag with
      | .lt, 1 | .le, 1 => s.relate a b
      | .lt, 0 | .le, 0 => s.relate b a
      | .eq, 1 => (s.relate a b).relate b a
      | _, _ => s
    match op, tag with
    | .lt, 1 => match s.bnd n b with | some m => if m = 0 then s else s.le n a (m - 1) | none => s
    | .lt, 0 => match s.bnd n a with | some m => s.le n b m | none => s
    | .le, 1 => match s.bnd n b with | some m => s.le n a m | none => s
    | .le, 0 => match s.bnd n a with | some m => if m = 0 then s else s.le n b (m - 1) | none => s
    | .eq, 1 =>
      let s := match s.bnd n b with | some m => s.le n a m | none => s
      match s.bnd n a with | some m => s.le n b m | none => s
    | _, _ => s
  | none => s

def wordOf (bits : Nat) : ArithOp → Option Nat → Option Nat → Option Nat
  | .add, some a, some b => if a + b < 2 ^ bits then some (a + b) else none
  | .mul, some a, some b => if a * b < 2 ^ bits then some (a * b) else none
  | .sub, some a, _ | .subx, some a, _ | .div, some a, _ | .mod, some a, _ | .shr, some a, _ => some a
  | .lt, _, _ | .le, _, _ | .eq, _, _ => some 1
  | _, _, _ => none

def primNat (s : St) (f : Lean.Name) (xs : List Var) : Option Nat :=
  let m := match Prim.op? f, xs with
    | some (.arr c .size), _ => some (c.element.arraySizeBound s.bits)
    | some (.str .byteSize), _ | some (.str .nextFast), _ => some (Narrow.smallMaxOn s.bits)
    | some (.str .length), _ => some (2 ^ (s.bits - 3))
    | some (.conv c .nat), [a] => Option.merge min c.max? s.word[a]?
    | some (.num .nat op), [a, b] =>
      let ma := s.nat[a]?
      let mb := s.nat[b]?
      match op with
      | .add => (· + ·) <$> ma <*> mb
      | .mul => (· * ·) <$> ma <*> mb
      | .shl => if ma == some 0 then some 0 else (· <<< ·) <$> ma <*> mb.filter (· < s.bits)
      | .land => Option.merge min ma mb
      | .sub | .div | .mod | .shr => ma
      | .pow | .decEq | .decLt | .decLe | .lor | .xor => none
    | _, _ => none
  m.filter (· ≤ Narrow.smallMaxOn s.bits)

def maskMax (bits : Nat) : Ty → Nat
  | .usize => 2 ^ bits - 1
  | .bool | .u8 => 2 ^ 8 - 1
  | .u16 => 2 ^ 16 - 1
  | .u32 => 2 ^ 32 - 1
  | .u64 | .f64 | .f32 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => 2 ^ 64 - 1

def natOf (s : St) (ck : Option Conv.Kind) : Expr → Option Nat
  | .lit (.nat n) => if n ≤ Narrow.smallMaxOn s.bits then some n else none
  | .var y => s.nat[y.var]?
  | .conv _ y => if ck == some .natBox then some (match s.word[y.var]? with | some b => min b (Narrow.smallMaxOn s.bits) | none => Narrow.smallMaxOn s.bits) else none
  | .prim f xs => primNat s f (xs.map (·.var))
  | .op (.arr .size el) _ => some (el.arraySizeBound s.bits)
  | _ => catchall% none

def wordOfE (s : St) (ck : Option Conv.Kind) : Expr → Option Nat
  | .lit (.int _ n) => if n < 2 ^ 64 then some n else none
  | .lit (.bool b) => some (if b then 1 else 0)
  | .var y => s.word[y.var]?
  | .op (.arr .usize el) _ => some (el.arrayExtent s.bits)
  | .prim f xs => match Prim.op? f, xs with
    | some (.arr c .usize), _ => some (c.element.arrayExtent s.bits)
    | some (.num t .land), [a, b] => if Prim.unsigned.contains t then Option.merge min s.word[a.var]? s.word[b.var]? else none
    | _, _ => none
  | .conv cv y => if ck == some .natSmall && cv.held.isWord then some (match s.nat[y.var]? with | some b => min b (maskMax s.bits cv.held) | none => maskMax s.bits cv.held) else none
  | .arith op a b => wordOf s.bits op s.word[a.var]? s.word[b.var]?
  | .natCmp .. => some 1
  | _ => catchall% none

def cmpOf (s : St) (x : Var) (e : Expr) : Option (ArithOp × Var × Var × Bool) :=
  let c : Option (ArithOp × Var × Var × Bool) := match e with
    | .var y => s.cmp[y.var]?
    | .arith op a b => if op matches .lt | .le | .eq then some (op, a.var, b.var, false) else none
    | .natCmp op a b _ => some (op, a.var, b.var, true)
    | .prim f [a, b] => (Narrow.natCmp? f).map fun op => (op, a.var, b.var, true)
    | _ => catchall% none
  c.filter fun (_, a, b, _) => a != x && b != x

private def lowerOf (s : St) (ck : Option Conv.Kind) (e : Expr) (nat word : Option Nat) : Nat :=
  let low (x : Operand) := s.lower.getD x.var 0
  match e with
  | .lit (.nat _) => nat.getD 0
  | .lit (.int t n) => if t.isWord && n ≤ maskMax s.bits t then n else 0
  | .var y => low y
  | .conv cv y =>
    if ck == some .natBox || (ck == some .natSmall && cv.held.isWord && s.nat[y.var]?.any (· ≤ maskMax s.bits cv.held)) then low y else 0
  | .arith .add a b => if word.isSome then low a + low b else 0
  | .prim f [a, b] => if nat.isSome && Prim.numOp? .nat f == some .add then low a + low b else 0
  | _ => catchall% 0

def linksOf (s : St) (ck : Option Conv.Kind) (x : Var) (e : Expr) : List (Var × Int × LK) :=
  let add (a b : Operand) (k : LK) :=
    [(a.var, -Int.ofNat (s.lower.getD b.var 0), k), (b.var, -Int.ofNat (s.lower.getD a.var 0), k)]
  let l : List (Var × Int × LK) := match e with
    | .var y => [(y.var, 0, .same)]
    | .conv cv y => match ck with
      | some .natSmall => if (cv.held matches .usize | .u64) && (s.nat[y.var]?).any (· ≤ maskMax s.bits cv.held) then [(y.var, 0, .nat)] else []
      | some .natBox => [(y.var, 0, .word)]
      | some .box | some .unbox | some .rebox | some .retag | some .reshape | none => []
    | .arith .sub a b | .arith .subx a b => match s.word[b.var]? with | some m => [(a.var, Int.ofNat m, .word)] | none => []
    | .arith .add a b => if (wordOf s.bits .add s.word[a.var]? s.word[b.var]?).isSome then add a b .word else []
    | .prim f [a, b] =>
      if Prim.numOp? .nat f == some .sub then (match s.nat[b.var]? with | some m => [(a.var, Int.ofNat m, .nat)] | none => [])
      else if Prim.numOp? .nat f == some .add then add a b .nat else []
    | _ => catchall% []
  l.filter (·.1 != x)

def backOf (ck : Option Conv.Kind) (x : Var) (e : Expr) : List (Var × LK) :=
  let l : List (Var × LK) := match e with
    | .var y => [(y.var, .same)]
    | .conv cv y => match ck with
      | some .natBox => [(y.var, .nat)]
      | some .natSmall => if cv.held matches .usize | .u64 then [(y.var, .word)] else []
      | some .box | some .unbox | some .rebox | some .retag | some .reshape | none => []
    | _ => catchall% []
  l.filter (·.1 != x)

def step (s : St) (ck : Option Conv.Kind) (x : Var) (t : Ty) (e : Expr) : St :=
  let nat := natOf s ck e
  let word := wordOfE s ck e
  let lower := lowerOf s ck e nat word
  let cmp := cmpOf s x e
  let edges := linksOf s ck x e
  let s := s.forget x
  let links := match edges with | [] => s.links | l => s.links.insert x l
  { bits := s.bits, nat := setO s.nat x nat, word := setO s.word x word, ty := s.ty.insert x t,
    lower := if lower == 0 then s.lower else s.lower.insert x lower,
    cmp := match cmp with | some c => s.cmp.insert x c | none => s.cmp,
    links := (backOf ck x e).foldl (fun m (y, k) => m.insert y ((x, 0, k) :: (m[y]?.getD []))) links }

def viol (decls : HashMap Lean.Name Decl) (s : St) (ck : Option Conv.Kind) (e : Expr) : List String :=
  match e with
  | .conv cv y => match ck with
    | some .natSmall =>
      let ty := cv.held
      (match s.ty[y.var]? with
        | some t => if t == .obj then [] else [s!"natSmall of x_{y}, a {t.show}: a Nat fact on a variable that is no longer a Nat object (I8)"]
        | none => []) ++
      (match s.nat[y.var]? with
        | some b =>
          if ty == .f64 && b > 2 ^ 53 - 1 then [s!"natSmall f64 of x_{y}: shown at most {b}, not 2^53-1, where the conversion is exact (I8)"]
          else if ty == .f32 && b > 2 ^ 24 then [s!"natSmall f32 of x_{y}: shown at most {b}, not 2^24, where the conversion is exact (I8)"]
          else []
        | none => [s!"natSmall of x_{y}: not shown to be a tagged scalar (I8)"])
    | some .natBox => match s.word[y.var]? with
      | some b => if b ≤ Narrow.smallMaxOn s.bits then [] else [s!"natBox of x_{y}: shown at most {b}, not below 2^{s.bits - 1} (I8)"]
      | none => [s!"natBox of x_{y}: not shown below 2^{s.bits - 1} (I8)"]
    | some .box | some .unbox | some .rebox | some .retag | some .reshape | none => []
  | .natCmp _ a b sr =>
    let y := if sr then b.var else a.var
    if (s.nat[y]?).isSome then [] else [s!"natCmp: x_{y}, the side it reads as a tagged scalar, is not shown to be one (I8)"]
  | .arith .subx a b => if s.provesLe b.var a.var then [] else [s!"subx x_{a} - x_{b}: x_{b} ≤ x_{a} not shown (I8)"]
  | .call g ys => match decls[g]? with
    | some dg => (dg.formals.zip ys).zipIdx.filterMap fun ((p, y), i) => p.bound.bind fun B =>
      match s.bnd (s.ty[y.var]? == some .obj) y.var with
      | some m => if m ≤ B then none else some s!"argument {i} (x_{y}) of the call of `{g}` is shown at most {m}, not {B} (Decl.bounds, I8)"
      | none => some s!"argument {i} (x_{y}) of the call of `{g}` is not shown at most {B} (Decl.bounds, I8)"
    | none => []
  | .lit _ | .var _ | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => []

def St.args (s : St) (ys : List Var) : Args := ys.map fun y => (s.nat[y]?, s.word[y]?)

private def maxO : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

def join (p q : Args) : Args := (p.zip q).map fun ((a, b), (c, d)) => (maxO a c, maxO b d)

def within (p a : Args) : Bool :=
  (p.zip a).all fun ((pn, pw), (an, aw)) => (pn.all fun b => an.any (· ≤ b)) && (pw.all fun b => aw.any (· ≤ b))

def once (ps : List (Var × Place.TL)) (x : Var) : Bool := (ps.filter (·.1 == x)).length == 1

def St.enter (s : St) (ps : List (Var × Place.TL)) (p : Args) : St :=
  let s := ps.foldl (fun s (x, t) => let s := s.forget x; { s with ty := s.ty.insert x t.lay }) s
  (ps.zip p).foldl (fun s ((x, _), (n, w)) => if once ps x then { s with nat := setO s.nat x n, word := setO s.word x w } else s) s

def meet (a b : HashMap Var Nat) : HashMap Var Nat := a.filterMap fun x n => b[x]?.map (max n)

def freeFacts (out : HashSet Var) : List St → HashMap Var Nat × HashMap Var Nat
  | s :: rest =>
    let keep (m : HashMap Var Nat) := m.filter fun x _ => !out.contains x
    rest.foldl (fun (n, w) t => (meet n t.nat, meet w t.word)) (keep s.nat, keep s.word)
  | [] => ({}, {})

def St.add (s : St) (f : HashMap Var Nat × HashMap Var Nat) : St :=
  { s with nat := f.1.fold (fun m x b => tight m x b) s.nat, word := f.2.fold (fun m x b => tight m x b) s.word }

def keeps (f : HashMap Var Nat × HashMap Var Nat) (t : St) : Bool :=
  f.1.toList.all (fun (x, b) => t.nat[x]?.any (· ≤ b)) && f.2.toList.all (fun (x, b) => t.word[x]?.any (· ≤ b))

def R.app (a b : R) : R := ⟨a.viol ++ b.viol, a.calls ++ b.calls⟩

def widen (bits : Nat) : Option Nat × Option Nat → Option Nat × Option Nat
  | (n, w) => (n.map fun _ => Narrow.smallMaxOn bits, w.map fun _ => 2 ^ 64 - 1)

def fixArgs {n : Type → Type} [Monad n] (bits : Nat) (w : Args → n (List Args × α)) (p0 : Args) : n (Args × α) := do
  let (j0, r0) ← w p0
  let p1 := j0.foldl join p0
  if p1 == p0 then return (p0, r0)
  let (j1, r1) ← w p1
  let p2 := j1.foldl join p1
  if p2 == p1 then return (p1, r1)
  let p3 := (p1.zip p2).map fun (a, b) => if a == b then a else widen bits b
  let (j3, r3) ← w p3
  let p4 := j3.foldl join p0
  let (j4, r4) ← w p4
  if j4.all (within p4) then return (p4, r4)
  if j3.all (within p3) then return (p3, r3)
  let p5 := (p1.zip p2).map fun (a, b) => if a == b then a else (none, none)
  return (p5, (← w p5).2)

def first (n : Nat) : List Args → Args
  | a :: rest => rest.foldl join a
  | [] => List.replicate n (none, none)

abbrev Jumps := HashMap JoinId (List (Args × St))

def walk (decls : HashMap Lean.Name Decl) : Analysis (Analysis.T Id (List (Args × St))) St (List (Args × St)) R where
  node s _ fc := match fc with
    | .let x t _ e (_, k) => do
      let ck := match e with
        | .conv cv _ => some (cv.kind t.key)
        | _ => catchall% none
      let here := viol decls s ck e
      let calls := match e with
        | .call g ys => [(g, s.args (ys.map (·.var)))]
        | _ => []
      let r ← k (step s ck x t.lay e)
      return { r with viol := here ++ r.viol, calls := calls ++ r.calls }
    | .cases x alts d => do
      let rs ← alts.mapM fun a => a.2.2 (s.learn x a.1)
      let other := match alts.map (·.1) with
        | [0] => s.learn x 1
        | [1] => s.learn x 0
        | _ => s
      let rd : R ← match d with | some (_, a) => a other | none => pure {}
      return rs.foldr R.app rd
    | .inc _ _ (_, k) | .dec _ (_, k) => k s
    | .ret _ | .unreachable | .jp .. | .jmp .. => pure {}
  jump s _ ys js := pure (some (js.getD [] ++ [(s.args (ys.map (·.var)), s)]), {})
  jp s p k b := do
    let (rk, jk) ← k s none
    let jk := jk.getD []
    let f := freeFacts (p.k.foldTL (fun s x _ => s.insert x) (p.body.foldTL (fun s x _ => s.insert x) (p.ps.foldl (·.insert ·.1) {}))) (jk.map (·.2))
    let t0 ← getThe Jumps
    let (q, rb, jb, t) ← fixArgs s.bits (fun q => do
      MonadStateOf.set t0
      let (rb, jb) ← b ((s.add f).enter p.ps q) none
      let jb := jb.getD []
      return (jb.map (·.1), rb, jb, ← getThe Jumps)) (first p.ps.length (jk.map (·.1)))
    MonadStateOf.set t
    let bad := ((jk ++ jb).map (·.1)).filter fun a => !within q a
    let lost := (jb.map (·.2)).any fun t => !keeps f t
    let viol := rk.viol ++ rb.viol ++ (if bad.isEmpty then [] else [s!"join point {p.j}: a jump passes an argument outside its parameter's facts (I8 walk)"]) ++
        (if lost then [s!"join point {p.j}: a jump from its body loses a fact of a variable the body reads (I8 walk)"] else [])
    return { viol, calls := rk.calls ++ rb.calls }

def fast (d : Decl) : Bool := d.madeWith .fast

def paps (c : Code) : List Lean.Name := c.paps.map (·.1)

def entry (bits : Nat) (E : HashMap Lean.Name Args) (d : Decl) : St :=
  let params := d.params
  let s := ({ bits } : St).enter params (if fast d then E[d.name]?.getD [] else [])
  d.bounds.foldl (fun s (z, b) => if once params z then s.le (s.ty[z]? == some .obj) z b else s) s

def nats (d : Decl) : List String :=
  d.formals.filterMap fun p =>
    if !p.tl.facts.nat || p.tl.lay == .obj then none else some s!"x_{p.x} is in Decl.nats (a Nat parameter) but has type {p.tl.lay.show} (I8)"

end Facts

def facts (bits : Nat) (p : Program) : Array (Lean.Name × String) :=
  let decls : HashMap Lean.Name Decl := p.declMap
  let closed := HashSet.ofList (p.decls.flatMap (Facts.paps ·.body))
  let fasts := p.decls.filter fun d => Facts.fast d && !closed.contains d.name
  let targets := HashSet.ofList (fasts.map (·.name))
  let walk (E : HashMap Lean.Name Facts.Args) (d : Decl) :=
    (Facts.walk decls).eval (Facts.entry bits E d) d.body
  let base := p.decls.map fun d => (d, walk {} d)
  let index (other : Bool) (rows : List (Decl × Facts.R)) : HashMap Lean.Name (List Facts.Args) :=
    rows.foldr (fun (d, r) m => r.calls.foldr (fun (g, args) m =>
      if targets.contains g && (!other || g != d.name) then m.insert g (args :: m.getD g []) else m) m) {}
  let initial := index true base
  let E0 : HashMap Lean.Name Facts.Args := fasts.foldl (fun m d => m.insert d.name (Facts.first d.formals.length (initial.getD d.name []))) {}
  let run (E : HashMap Lean.Name Facts.Args) :=
    let rows := base.map fun (d, r) =>
      if Facts.fast d && !(E.getD d.name []).isEmpty then (d, walk E d) else (d, r)
    (rows, index false rows)
  let grow (E : HashMap Lean.Name Facts.Args) (calls : HashMap Lean.Name (List Facts.Args)) : HashMap Lean.Name Facts.Args :=
    fasts.foldl (fun m d => m.insert d.name ((calls.getD d.name []).foldl Facts.join (E[d.name]?.getD []))) {}
  let r1 := run E0
  let E1 := grow E0 r1.2
  let (E, rs, calls) := if fasts.all (fun d => E1[d.name]? == E0[d.name]?) then (E0, r1) else
    let r2 := run E1
    let E2 := grow E1 r2.2
    if fasts.all (fun d => E2[d.name]? == E1[d.name]?) then (E1, r2) else
    let E' (f : Facts.Args → Facts.Args → Facts.Args) : HashMap Lean.Name Facts.Args :=
      fasts.foldl (fun m d => m.insert d.name (f (E1[d.name]?.getD []) (E2[d.name]?.getD []))) {}
    let E3 := E' fun a b => (a.zip b).map fun (x, y) => if x == y then x else Facts.widen bits y
    let r3 := run E3
    let ok (E : HashMap Lean.Name Facts.Args) (calls : HashMap Lean.Name (List Facts.Args)) :=
      fasts.all fun d => (calls.getD d.name []).all (Facts.within (E[d.name]?.getD []))
    let N := grow E0 r3.2
    let rN := run N
    if ok N rN.2 then (N, rN) else
    if ok E3 r3.2 then (E3, r3) else
    let E4 := E' fun a b => (a.zip b).map fun (x, y) => if x == y then x else (none, none)
    (E4, run E4)
  let bad := fasts.filterMap fun d =>
    if (calls.getD d.name []).all (Facts.within (E[d.name]?.getD [])) then none
    else some (d.name, s!"a call passes an argument outside the facts of `{d.name}`'s parameters (I8 walk)")
  (rs.flatMap (fun (d, r) => (Facts.nats d ++ r.viol).map (d.name, ·)) ++ bad).toArray

def program (prev : Option Program) (p : Program) (typed : Bool) : Array (Lean.Name × String) :=
  let c : Ctx := { decls := p.declMap, exts := p.extMap, typed, ret := .obj }
  let before : HashMap Lean.Name Decl := (prev.map fun q => q.declMap).getD {}
  p.decls.foldl (fun out d => out ++ (decl c before[d.name]? d).map (d.name, ·)) #[]

end Hpl.Check
