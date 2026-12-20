module

import Hpl.Front.CodeKit
public import Hpl.Pass.Unique.Roots
public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Pass.Imply
import Hpl.Spec.Fuse
import Hpl.Pass.RCTab
import Hpl.Front.Par
import Hpl.Front.WalkP
import Gear.Dedup
import Gear.Fix
public import Hpl.Front.Codec
import Hpl.Front.PrimSym
open Gear

public section

namespace Hpl.Take

open Std (HashMap)

private def access (ops : HashMap Lean.Name AOp) : Expr → Option (AOp × Var × Option Var)
  | .prim f xs => match ops[f]?, xs with
    | some .get!, [_, _, a, i] => some (.get!, a, some i)
    | some .get, [_, a, i, _] => some (.get, a, some i)
    | some .uget, [_, a, i, _] => some (.uget, a, some i)
    | some .set!, [_, a, i, _] => some (.set!, a, some i)
    | some .set, [_, a, i, _, _] => some (.set, a, some i)
    | some .uset, [_, a, i, _, _] => some (.uset, a, some i)
    | some .size, [_, a] => some (.size, a, none)
    | some .usize, [_, a] => some (.usize, a, none)
    | _, _ => none
  | _ => none

private def isWrite : AOp → Bool
  | .set! | .set | .uset => true
  | _ => false

private def classes (defs : HashMap Var Expr) (tys : HashMap Var Place.TL) : HashMap Var Var := Id.run do
  let litKey : Expr → Option Nat
    | .lit (.nat n) => some n
    | .lit (.int .usize n) => some n
    | .lit (.bool _) | .lit (.f64 _) | .lit (.f32 _) | .lit (.erased) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .lit (.int .bool _) | .lit (.int .u8 _) | .lit (.int .u16 _) | .lit (.int .u32 _) | .lit (.int .u64 _) | .lit (.int .f64 _) | .lit (.int .f32 _) | .lit (.int .obj _) | .lit (.int .int _) | .lit (.int (.struct ..) _) | .lit (.int (.arr ..) _) | .lit (.int (.adt ..) _) | .lit (.int (.sum ..) _) | .lit (.int .u128 _) | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => none
  let mut edges : Array (Var × Var) := #[]
  let mut lits : HashMap Nat Var := {}
  for (y, e) in defs.toList do
    match e with
    | .var x => if tys[y]?.isSome && tys[y]?.map (·.lay) == tys[x.var]?.map (·.lay) then edges := edges.push (y, x.var)
    | .conv c x =>
      let k := c.kind (((tys[y]?).map (·.key)).getD .anyTy)
      if k == .natBox || (k == .natSmall && c.held == .usize) then edges := edges.push (y, x)
    | .lit .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. =>
      if let some n := litKey e then
        match lits[n]? with
        | some z => edges := edges.push (y, z)
        | none => lits := lits.insert n y
  let find (p : HashMap Var Var) (x : Var) : Var := chase p (fun x y => if y == x then .inr x else .inl y) id p.size x
  let mut p : HashMap Var Var := {}
  for (x, y) in edges do
    let (rx, ry) := (find p x, find p y)
    if rx != ry then p := p.insert rx ry
  return p.fold (fun m x _ => m.insert x (find p x)) {}

structure Ent where
  j : JoinId
  body : Code
  env : List Ent
  res : Option (Except String (Bool × List JoinId)) := none
  redo : Var → (Var → Bool) → Except String (Bool × List JoinId) := fun _ _ => .ok (false, [])

mutual
noncomputable def Ent.depth : Ent → Nat
  | ⟨_, body, env, _, _⟩ => sizeOf body + Ent.depthAll env + 1
noncomputable def Ent.depthAll : List Ent → Nat
  | [] => 0
  | e :: es => max e.depth (Ent.depthAll es)
end

private theorem Ent.depth_le {env : List Ent} (h : e ∈ env) : e.depth ≤ Ent.depthAll env := by
  induction env with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Ent.depthAll]; omega
    · have := ih h; simp only [Ent.depthAll]; omega

private theorem Ent.lt_depthAll {env : List Ent} (h : e ∈ env) : sizeOf e.body + Ent.depthAll e.env < Ent.depthAll env := by
  have := Ent.depth_le h
  obtain ⟨_, _, _, _, _⟩ := e
  simp only [Ent.depth] at this; simp only; omega

private def mentionsDeep (a : Var) (env : List Ent) (c : Code) : Bool :=
  Version.mentions a c || env.any fun e => c.jumpsTo e.j && mentionsDeep a e.env e.body
termination_by Ent.depthAll env
decreasing_by have := Ent.lt_depthAll ‹_ ∈ env›; omega

private def writesAt (ops : HashMap Lean.Name AOp) (a : Var) (si : Var → Bool) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => (match access ops e with
      | some (op, a', some i') => isWrite op && a' == a && si i'
      | _ => false)
  | _ => false

private def writtenAt (ops : HashMap Lean.Name AOp) (a : Var) (si : Var → Bool) (c : Code) : List Var := c.collect fun
  | .let _ _ _ e _ => (match access ops e, e with
      | some (op, a', some i'), .prim _ [_, _, _, v] | some (op, a', some i'), .prim _ [_, _, _, v, _] =>
        if isWrite op && a' == a && si i' then [v] else []
      | _, _ => [])
  | _ => []

def flows (ps : HashMap JoinId (List Var)) (skip : Expr → Bool := fun _ => false) (c : Code) : List (List Var × Var) :=
  Code.walk (ρ := HashMap JoinId (List Var)) (γ := List (List Var × Var)) (fun ps _ fc => match fc with
  | .let y _ _ e k => (if skip e then [] else [(Expr.vars e, y)]) ++ k ps
  | .jp j qs _ b k => b ps ++ k (ps.insert j (qs.map (·.1)))
  | .jmp j xs => ((xs.zip (ps.getD j [])).map fun (x, q) => ([x], q))
  | .cases _ alts d => alts.flatMap (·.2 ps) ++ (d.map (· ps)).getD []
  | .inc _ _ k | .dec _ k => k ps
  | .ret _ | .unreachable => []) ps c

private def derived (fl : Array (List Var × Var)) (x : Var) : Std.HashSet Var :=
  let round (s : Std.HashSet Var) : Std.HashSet Var :=
    fl.foldl (fun s (xs, y) => if !s.contains y && xs.any s.contains then s.insert y else s) s
  Fix.shrink (fun s => (fl.filter fun (_, y) => !s.contains y).size) round (({} : Std.HashSet Var).insert x)

private def writeAt (ops : HashMap Lean.Name AOp) (a : Var) (si : Var → Bool) (e : Expr) : Bool :=
  match access ops e with
  | some (op, a', some i') => isWrite op && a' == a && si i'
  | _ => false

private def consumes (ops : HashMap Lean.Name AOp) (masks : HashMap Lean.Name (List Bool)) (a : Var) (si : Var → Bool) (s : Std.HashSet Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => (match e with
      | .call f xs | .prim f xs =>
        !writeAt ops a si e && (let m := masks.getD f []; xs.zipIdx.any fun pa => s.contains pa.1 && !m.getD pa.2 false)
      | .ap f xs => (f :: xs).any (s.contains ·.var)
      | .pap _ _ _ xs => xs.any (s.contains ·.var)
      | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => false
      | .op o xs => !writeAt ops a si e && (let m := o.mask; xs.zipIdx.any fun pa => s.contains pa.1 && !m.getD pa.2 false))
  | _ => false

private def opens (tys : HashMap Var Place.TL) (s : Std.HashSet Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => (match e with
      | .proj _ y => s.contains y
      | .ctor _ _ _ _ fs => fs.any (s.contains ·.2)
      | .lit .. | .var .. | .call .. | .prim .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false)
  | .cases y .. => s.contains y && (((tys[y.var]?).map fun (t : Place.TL) => t.lay).getD Ty.obj).isObj
  | .ret y => s.contains y
  | .jp .. | .inc .. | .dec .. | .jmp .. | .unreachable => false

private def placeholder : String := "the program stores a placeholder"

private def walk (ops : HashMap Lean.Name AOp) (ph : Var → Bool) (a : Var) (si : Var → Bool) (rs : Bool) (env : List Ent) (c : Code) : Except String (Bool × List JoinId) :=
  Code.walkP (ρ := Bool × List Ent) (γ := Except String (Bool × List JoinId)) (fun (rs, env) _ fc => match fc with
  | .let y _ _ e (k, fk) => do
    match access ops e with
    | some (op, a', some i') =>
      if a' == a && !isWrite op && rs && (Expr.vars e).count a == 1 then return ← fk (rs, env)
      if a' == a && isWrite op && si i' then
        unless (Expr.vars e).count a == 1 do throw s!"x_{y} uses the array twice"
        if (Expr.vars e).getD 3 a |> ph then throw placeholder
        if mentionsDeep a env k then throw s!"the array is used after the write x_{y}"
        return (true, [])
    | some (_, a', none) => if a' == a then return ← fk (rs, env)
    | none => pure ()
    if (Expr.vars e).contains a then
      unless rs && !mentionsDeep a env k do throw s!"x_{y} uses the array{if rs then " before its write" else ""}"
      return (true, [])
    fk (rs, env)
  | .inc x _ (_, k) | .dec x (_, k) => do
    if x == a then throw "a count operation on the array"
    k (rs, env)
  | .jp j _ _ (b, fb) (_, fk) => fk (rs, { j, body := b, env, res := some (fb (rs, env)) } :: env)
  | .jmp j xs => do
    match env.find? (·.j == j) with
    | none => throw s!"a jump to join point {j}, not in scope"
    | some e =>
      if xs.any (·.var == a) then
        unless rs && !mentionsDeep a e.env e.body do throw s!"the array is passed to join point {j}"
        return (true, [])
      match e.res with
      | some r => r
      | none =>
        if !mentionsDeep a e.env e.body then return (false, [])
        match e.redo a si with
        | .error m => throw s!"join point {j}: {m}"
        | .ok (w, ns) =>
          unless w do throw s!"join point {j} does not write the element back on every path"
          unless ns.isEmpty do throw s!"join point {j} jumps to another join point that uses the array"
          return (true, [j])
  | .cases x alts d => do
    if x.var == a then throw "a match on the array"
    let rs ← (alts.map (·.2.2) ++ d.toList.map (·.2)).mapM (· (rs, env))
    return (rs.all (·.1), dedup (rs.flatMap (·.2)))
  | .ret x => do
    if x.var == a && !rs then throw "the array is returned"
    return (x.var == a, [])
  | .unreachable => return (true, [])) (rs, env) c

private def appendArg (js : List JoinId) (v : Var) (n : Option Nat) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { jmp := fun _ j xs => if js.contains j && n.all (· == xs.length) then .jmp j (xs ++ [.of v]) else .jmp j xs }) () c

private def phOk : Ty → Bool
  | .obj | .adt _ | .arr _ => true
  | .struct _ { fields := fs, .. } => fs.all fun pa => pa.2 matches .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 || phOk pa.2
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .int | .sum .. | .u128 => false

private structure St where
  next : Var
  done : List Var := []
  hit : Option (Var × Place.TL) := none
  log : Array Event := #[]
  nextJ : JoinId
  reads : Nat := 0
  hits : Nat := 0

private abbrev M := StateM St

private instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }
private instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }

private structure Ctx where
  fn : Lean.Name
  ops : HashMap Lean.Name AOp
  tys : HashMap Var Place.TL
  ph : Var → Bool := fun _ => false
  flows : Array (List Var × Var) := #[]
  body : Code := .unreachable
  masks : HashMap Lean.Name (List Bool) := {}
  cls : HashMap Var Var := {}
  mem : HashMap Var (List Var) := {}
  litv : HashMap Var Nat := {}
  size : Lean.Name
  fset : Lean.Name
  uset : Lean.Name

private def Ctx.same (c : Ctx) (x y : Var) : Bool := x == y || c.cls.getD x x == c.cls.getD y y

private def Ctx.ne (c : Ctx) (x y : Var) : Bool := match c.litv[c.cls.getD x x]?, c.litv[c.cls.getD y y]? with
  | some m, some n => m != n
  | _, _ => false

private def Ctx.inScope (c : Ctx) (sc : Std.HashSet Var) (t : Ty) (x : Var) : Option Var :=
  (x :: (c.mem.getD (c.cls.getD x x) [])).find? fun y => (y == x || sc.contains y) && c.tys[y]?.map (·.lay) == some t

private def eqTest (c : Ctx) (sc : Std.HashSet Var) (j i : Var) : M ((Code → Code) × Var) := do
  let q ← fresh
  if let (some ju, some iu) := (c.inScope sc .usize j, c.inScope sc .usize i) then
    return ((.let q (.cmp) false (.arith .eq (.of ju) (.of iu)) ·), q)
  let boxed (v : Var) : M ((Code → Code) × Var) := do
    if let some o := c.inScope sc .obj v then return (id, o)
    let b ← fresh
    return ((.let b Place.TL.nat false (.natBox (.of v)) ·), b)
  let (wj, jo) ← boxed j
  let (wi, io) ← boxed i
  return (fun k => wj (wi (.let q (.cmp) false (.natCmp .eq (.of jo) (.of io) true) k)), q)

private def restores (c : Ctx) (a2 i x er : Var) (ta : Place.TL) (lt : Option Var) (u : Bool) (sc : Std.HashSet Var) (code : Code) : M Code :=
  Code.walkP (ρ := Std.HashSet Var) (γ := M Code) (fun sc _ fc => match fc with
  | .let y t ct e (k, fk) => do
    match access c.ops e with
    | some (rop, a', some j) =>
      if a' == a2 && !isWrite rop then return ← read sc y t ct e rop j (← fk (sc.insert y))
    | _ => pure ()
    let w := match access c.ops e with
      | some (op, a', some i') => isWrite op && a' == a2 && c.same i' i
      | some (_, a', none) => a' == a2
      | none => false
    if w || !(Expr.vars e).contains a2 then return .let y t ct e (← fk (sc.insert y))
    back fun a3 => .let y t ct (Version.renameExpr ((∅ : HashMap Var Var).insert a2 a3) e) k
  | .ret y => if y.var == a2 then back fun a3 => .ret { y with var := a3 } else return .ret y
  | .jmp j xs => if xs.any (·.var == a2) then back fun a3 => .jmp j (xs.map fun z => if z.var == a2 then { z with var := a3 } else z) else return .jmp j xs
  | .jp j ps jc (_, b) (_, k) => do
    let b ← b (ps.foldl (fun s pa => s.insert pa.1) sc)
    return .jp j ps jc b (← k sc)
  | .cases y alts d => do
    let alts ← alts.mapM fun pa => return (pa.1, ← pa.2.2 sc)
    return .cases y alts (← d.mapM (·.2 sc))
  | .inc y n (_, k) => return .inc y n (← k sc)
  | .dec y (_, k) => return .dec y (← k sc)
  | .unreachable => return .unreachable) sc code
where
  back (use : Var → Code) : M Code := do
    let a3 ← fresh
    match lt with
    | none => return .let a3 ta false (.prim (if u then c.uset else c.fset) ([er, a2, i, x, er].map .of)) (use a3)
    | some lt =>
      let a4 ← fresh
      let j ← freshJ
      return .jp j [(a3, ta)] {} (use a3) (.cases (.of lt) [(0, .jmp j [.of a2]), (1, .let a4 ta false (.prim c.fset ([er, a2, i, x, er].map .of)) (.jmp j [.of a4]))] none)
  read (scope : Std.HashSet Var) (y : Var) (t : Place.TL) (ct : Bool) (e : Expr) (rop : AOp) (j : Var) (k : Code) : M Code := do
    modify fun (s : St) => { s with reads := s.reads + 1 }
    if c.same j i && (rop matches .get | .uget || lt.isNone) then return .let y t false (.var (.of x)) k
    let r ← freshJ
    let slow : M Code := do
      let y2 ← fresh
      modify fun (s : St) => { s with done := y2 :: s.done }
      return .let y2 t ct e (.jmp r [.of y2])
    let inRange (body : Code) : M Code := match lt with
      | none => pure body
      | some lt => return .cases (.of lt) [(0, ← slow), (1, body)] none
    if c.same j i then return .jp r [(y, t)] {} k (← inRange (.jmp r [.of x]))
    let (w, q) ← eqTest c scope j i
    return .jp r [(y, t)] {} k (← inRange (w (.cases (.of q) [(0, ← slow), (1, .jmp r [.of x])] none)))

private def beforeClear (c : Ctx) (a : Var) (k : Code) : List (Var × Place.TL × Bool × Expr) × Code :=
  Code.walkP (ρ := Std.HashSet Var) (fun delayed node fc => match fc with
    | .let y t ct e (_, next) => Id.run do
      if let .call f xs := e then
        let mask := c.masks.getD f []
        if xs.any (·.var == a) && xs.zipIdx.all (fun (x, i) => !delayed.contains x.var && (x.var != a || mask.getD i false)) then
          let (reads, k) := next delayed
          return ((y, t, ct, e) :: reads, k)
      if e.vars.contains a || !Fuse.totalExpr {} e then return ([], node)
      let (reads, k) := next (delayed.insert y)
      return if reads.isEmpty then ([], node) else (reads, .let y t ct e k)
    | _ => catchall% ([], node)) {} k

private def take (c : Ctx) (env : List Ent) (sc : Std.HashSet Var) (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) (op : AOp) (a i : Var) (k : Code) : M (Option (Code × List JoinId)) := do
  let maybe (j : Var) := !c.ne j i
  if !(writesAt c.ops a maybe k || env.any (writesAt c.ops a maybe ·.body)) then return none
  let kept (why : String) : M (Option (Code × List JoinId)) := do
    modify fun s => { s with log := s.log.push (.kept c.fn x a why) }
    return none
  let si := c.same i
  if !(writesAt c.ops a si k || env.any (writesAt c.ops a si ·.body)) then
    return ← kept s!"no write at an index known equal to x_{i}"
  if let some (.arr el) := c.tys[a]?.bind (·.want) then
    if !el.holds then return ← kept "the element holds no reference"
    if !phOk el then return ← kept s!"no placeholder for the element type {el.show}"
  let (reads, k) := beforeClear c a k
  match walk c.ops c.ph a si true env k with
  | .error m => kept m
  | .ok (false, _) => kept "a path does not write the element back"
  | .ok (true, js) =>
    let dx := derived c.flows x
    if !((writtenAt c.ops a si k ++ env.flatMap (writtenAt c.ops a si ·.body)).any dx.contains) then
      return ← kept "the written value is not computed from the element"
    let dc := derived (flows {} (writeAt c.ops a si) c.body).toArray x
    if !consumes c.ops c.masks a si dc c.body then
      if let some (.arr (.struct ..)) := c.tys[a]?.bind (·.want) then
        return ← kept "no value computed from the element is consumed"
      if !opens c.tys dc c.body then
        return ← kept "no value computed from the element is consumed, taken apart, stored or returned"
    let some ta := c.tys[a]? | return ← kept s!"the source array x_{a} is unbound"
    let er ← fresh
    let ph ← fresh
    let a2 ← fresh
    modify fun (s : St) => { s with hit := some (a, ta), reads := reads.length, hits := s.hits + 1 }
    let k := Code.mapVars (.uses fun y => if y = a then a2 else y) k
    let fin (k : Code) : Code := appendArg js a2 none k
    let pre (c : Code) : Code := .let x t ct e (Code.wrapLets reads (.let er (.erased) false (.lit .erased) (.let ph (.erased) false (.lit .erased) c)))
    let sc := reads.foldl (fun s r => s.insert r.1) ((sc.insert x).insert a2)
    let logLine : M Unit := modify fun (s : St) =>
      { s with log := s.log.push (.taken c.fn x a js.length s.reads) }
    match op with
    | .uget =>
      let k ← restores c a2 i x er ta none true sc k
      logLine
      return some (pre (.let a2 ta false (.prim c.uset ([er, a, i, ph, er].map .of)) (fin k)), js)
    | .get =>
      let k ← restores c a2 i x er ta none false sc k
      logLine
      return some (pre (.let a2 ta false (.prim c.fset ([er, a, i, ph, er].map .of)) (fin k)), js)
    | _ =>
      let n ← fresh
      let lt ← fresh
      let k := fin (← restores c a2 i x er ta (some lt) false (sc.insert lt) k)
      logLine
      let a3 ← fresh
      let j ← freshJ
      let alts := [(0, .jmp j [.of a]), (1, .let a3 ta false (.prim c.fset ([er, a, i, ph, er].map .of)) (.jmp j [.of a3]))]
      return some (pre (.let n Place.TL.nat false (.prim c.size [.of er, .of a]) (.let lt (.cmp) false (.natCmp .lt (.of i) (.of n) true) (.jp j [(a2, ta)] {} k (.cases (.of lt) alts none)))), js)

private def go (c : Ctx) (env : List Ent) (sc : Std.HashSet Var) (code : Code) : M (Code × List JoinId) :=
  Code.walkP (ρ := List Ent × Std.HashSet Var) (γ := M (Code × List JoinId)) (fun (env, sc) node fc => match fc with
  | .let x t ct e (k, fk) => do
    if (← get).hit.isNone && !(← get).done.contains x then
      if let some (op, a, some i) := access c.ops e then
        if !isWrite op then
          modify fun s => { s with done := x :: s.done }
          if let some r ← take c env sc x t ct e op a i k then return r
    let (k, js) ← fk (env, sc.insert x)
    return (.let x t ct e k, js)
  | .jp j ps jc (_, fb) (_, fk) => do
    let (b, jb) ← fb (env, ps.foldl (fun s (p, _) => s.insert p) sc)
    let (k, jk) ← fk ({ j, body := b, env, redo := fun a si => walk c.ops c.ph a si false env b } :: env, sc)
    if jk.contains j then
      let some (a, ta) := (← get).hit | return (.jp j ps jc b k, jb ++ jk)
      let aj ← fresh
      let b := Code.mapVars (.uses fun y => if y = a then aj else y) b
      return (.jp j (ps ++ [(aj, ta)]) jc b (appendArg [j] a (some ps.length) k), jb ++ jk.erase j)
    return (.jp j ps jc b k, jb ++ jk)
  | .cases x alts d => do
    let mut out := []
    let mut js := []
    for pa in alts do
      let (a, j) ← pa.2.2 (env, sc)
      out := out ++ [(pa.1, a)]; js := js ++ j
    let d ← d.mapM (·.2 (env, sc))
    return (.cases x out (d.map (·.1)), js ++ ((d.map (·.2)).getD []))
  | .inc x n (_, k) => do let (k, js) ← k (env, sc); return (.inc x n k, js)
  | .dec x (_, k) => do let (k, js) ← k (env, sc); return (.dec x k, js)
  | .jmp .. | .ret _ | .unreachable => return (node, [])) (env, sc) code

private def hasRead (ops : HashMap Lean.Name AOp) (c : Code) : Bool := c.any fun
  | .let _ _ _ e _ => (match access ops e with
      | some (op, _, some _) => !isWrite op
      | _ => false)
  | _ => false

private def decl (c : Ctx) (d : Decl) : Option Decl × Array Event := Id.run do
  unless Imply.fresh ((Decl.binders d).map (·.1)) {} do
    return (none, if hasRead c.ops d.body then #[.shadowed d.name] else #[])
  let tys : HashMap Var Place.TL := d.tlMap
  let defs := Version.lets {} d.body
  let cls := classes defs tys
  let mem : HashMap Var (List Var) := (cls.fold (fun (m : HashMap Var (List Var)) x r => m.insert r (x :: m.getD r [])) {}).fold (init := {}) fun (m : HashMap Var (List Var)) r l => m.insert r (l.mergeSort (· ≤ ·))
  let litv : HashMap Var Nat := defs.fold (fun m y e => match e with
    | .lit (.nat n) | .lit (.int .usize n) => m.insert (cls.getD y y) n
    | .lit (.bool _) | .lit (.f64 _) | .lit (.f32 _) | .lit (.erased) | .lit (.str _) | .lit (.boxed ..) | .lit (.static _) | .lit (.int .bool _) | .lit (.int .u8 _) | .lit (.int .u16 _) | .lit (.int .u32 _) | .lit (.int .u64 _) | .lit (.int .f64 _) | .lit (.int .f32 _) | .lit (.int .obj _) | .lit (.int .int _) | .lit (.int (.struct ..) _) | .lit (.int (.arr ..) _) | .lit (.int (.adt ..) _) | .lit (.int (.sum ..) _) | .lit (.int .u128 _) | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => m) {}
  let c := { c with fn := d.name, tys, cls, mem, litv, ph := fun y => defs[y]?.any (· matches Expr.lit _ | Expr.ctor _ 0 0 0 []) }
  let sc0 : Std.HashSet Var := d.params.foldl (fun s (p, _) => s.insert p) {}
  let round (sb : St × Code) : St × Code :=
    let ((b, _), s) := (go { c with flows := (flows {} (fun _ => false) sb.2).toArray, body := sb.2 } [] sc0 sb.2).run { sb.1 with hit := none }
    (s, b)
  let (st, body) := Fix.shrink (fun sb => Code.nodeCount d.body - sb.1.hits) round (({ next := Decl.firstVar d, nextJ := d.firstJoin } : St), d.body)
  if st.hits == 0 then return (none, st.log)
  return (some { d with body }, st.log)

def program (p : Program) (exts : List ExtFn) (skip : Lean.Name → Bool) : Program × Array Event := Id.run do
  let ops : HashMap Lean.Name AOp := p.exts.foldl (fun m e => match e.aop? with
    | some op => m.insert e.name op
    | none => m) {}
  unless p.exts.any (fun e => e.aop?.any isWrite) do return (p, #[])
  let available := (p.addExtDefaults exts).exts
  let ext (o : AOp) : Option ExtFn := available.find? (·.standardOp? == some (.arr .arr o))
  let (some sz, some fs, some us) := (ext .size, ext .set, ext .uset) | return (p, #[])
  let c : Ctx := { fn := .anonymous, ops := (ops.insert sz.name .size).insert fs.name .set |>.insert us.name .uset, tys := {},
                   masks := RC.masksOf p, size := sz.name, fset := fs.name, uset := us.name }
  let (q, changed, log) := (p.mapDeclsM (m := StateM (Bool × Array Event)) fun d (changed, log) =>
    if d.keepsBody || skip d.name then (d, changed, log) else
    let (d', l) := decl c d
    (d'.getD d, changed || d'.isSome, log ++ l)).run (false, #[])
  unless changed do return (p, log)
  return (q.addExts [sz, fs, us], log)

end Hpl.Take

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def take : Pass Unit Unit phN phN where
  name := "take"
  Params := List ExtFn
  params c _ := c.pre.vexts ++ c.pre.hexts
  enabled c := !c.flags.off .take
  finish := .snapS
  run exts _ p := do
    let (q, log) := Take.program p exts (Unique.checkedFns p).contains
    events (.take log)
    return (.out q, ())

end Hpl.Pipeline.Passes
