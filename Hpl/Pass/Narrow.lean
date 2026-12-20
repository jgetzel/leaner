module

public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
public import Hpl.Sem.Interp.Own
public import Hpl.Pass.PassTypes
import Hpl.Front.Fresh
import Hpl.Front.PrimSym
import Hpl.Front.Analysis
public import Hpl.Front.DeclEq
import Gear.Fix
public import Hpl.Pass.VersionBase
public import Hpl.Pass.Narrow.Spec
public import Hpl.Pass.Narrow.Range
public import Hpl.Pass.Narrow.Cols
import Gear.Dedup
import Hpl.Front.IRKey
import Hpl.Front.Codec
public import Hpl.Pass.Extract
open Gear

public section

namespace Hpl.Narrow
open Hpl.Version (slowName)

abbrev Clones := Std.HashMap Lean.Name (Lean.Name × List (Nat × Nat) × List Entry)
abbrev Sums := Std.HashMap Lean.Name Sum × Std.HashMap Lean.Name (List Nat) × Bool

structure Env where
  bits : Nat
  clones : Clones := {}
  sums : Sums := ({}, {}, true)
  slowOf : Lean.Name → Lean.Name := slowName
  tag : Bool := true
  quiet : Lean.Name → Bool := fun _ => false

structure Run where
  decl : Decl
  log : Array String
  selfCalls : Array (List (Option Nat))
  ents : List Entry
  selfArgs : List (List Var)
  calls : Array (Lean.Name × List (Option Nat))
  tally : Tally

structure RunKey where
  seed : List (Var × Nat)
  lows : List (Var × Nat)
  entries : List Entry
  decl : Decl
  deriving BEq

instance : Hashable RunKey where
  hash k := hash (k.decl.name, k.seed, k.lows, k.entries)

structure Memo where
  env : Env
  runs : Std.HashMap RunKey Run := {}

def Memo.new (env : Env) : Memo := { env := env }

abbrev A := StateM Memo

private def analyse (env : Env) (d : Decl) (seed : List (Var × Nat)) (lows : List (Var × Nat)) (ents : List Entry) : Run :=
  let clones := env.clones
  let sums := env.sums
  let slowOf := env.slowOf
  let tag := env.tag
  let start := Decl.firstVar d
  let pv (i : Nat) : Var := ((d.formals[i]?).map (·.x)).getD 0
  let base? : Option Lean.Name := d.madeAs .fast
  let ents := ents.filter fun e => !(e matches .gseed .. | .gload ..) || base?.isSome
  let seed := seed ++ ents.filterMap fun | .gseed p b => some (pv p, b) | _ => none
  let mv : Facts Var Nat := seed.foldl (fun m (x, b) => m.insert x b) {}
  let lv : Facts Var Nat := (lows ++ ents.filterMap fun e => match e with | .lower p n => some (pv p, n) | _ => none).foldl (fun m (x, b) => m.insert x b) {}
  let fr : Facts (Var × Nat) (List (Var × Int)) :=
    ents.foldl (fun m e => (match e with | .rel p k j => m.insert (pv p, k) [(pv j, 0)] | _ => m)) {}
  let rl : Facts Var (List (Var × Int)) :=
    ents.foldl (fun m e => (match e with | .le p j => m.insert (pv p) [(pv j, 0)] | _ => m)) {}
  let ents := ents.filter fun e => match e with | .col p _ => sums.2.2 && base?.isSome && (colMask d [e] p).isSome | _ => true
  let colEnts := ents.filter fun e => match e with | .col _ k => k != elemCol | .gseed .. => true | _ => false
  let cl : Facts Var (List Nat) := colEnts.foldl (fun m e => match e with | .col p k => m.insert (pv p) (k :: m.getD (pv p) []) | _ => m) {}
  let sa : Std.HashMap Var (List Nat) := (if sums.2.2 then d.wants.toList else []).foldl (init := {}) fun m (x, t) => match t with
    | .arr el => (match allCols.filter (fun k => (colBit el k).isSome) with | [] => m | ks => m.insert x ks)
    | _ => m
  let c : Ctx := { bits := env.bits, cmpUses := Thunk.mk (fun _ => CmpUses.collect d.body), maxv := mv, minv := lv, frel := fr, rel := rl, into := intoOf rl, cl := clOf rl, clones := clones, sums := sums.1, natPos := sums.2.1, tag := tag, cols := cl, colEnts := colEnts, sarrs := sa, natUsed := (if sa.isEmpty then [] else natUses d.body),
                     gloads := (ents.filterMap fun | .gload x b => some (x, b) | _ => none),
                     deopt := (base?.map fun b => (slowOf b, d.formals.map (·.x), d.ret.produced d.ret.lay)), quiet := env.quiet,
                     objPs := if ents.any (· matches .gload ..) then
                       let nu := natUses d.body
                       objFields nu ((d.formals.map (·.x)).filter (!nu.contains ·)) d.body else [] }
  let (b, st) := ((go d.name).run c.start d.body).run { next := start }
  let (b, st) := match base? with
    | some base => if st.unproved.isEmpty then (b, st) else
      let (b, n) := (recheck d base (slowOf base) st.unproved b).run st.next
      (b, { st with next := n })
    | none => (b, st)
  let (b, st) := if st.wideNats.isEmpty then (b, st) else
    let b := (Code.dce (fun x e => e matches .wide .. || st.wideNats.contains x) b).1
    let bound := b.foldTL (fun s x _ => s.insert x) ({} : Std.HashSet Var)
    let st := st.wideOps.fold (init := st) fun st x f =>
      if bound.contains x then (note d.name x f .kept "read as a Nat too, beside its 128-bit word").run st |>.2 else st
    (b, st)
  let sm := seed.filter (·.2 ≤ smallMaxOn env.bits) |>.map (·.1)
  let flds : List (Var × Nat) := ents.filterMap fun (e : Entry) => match e with
    | .rel p k j => if sm.contains (pv j) then some (pv p, k) else none
    | _ => none
  let pre : List (Var × Place.TL × Expr) := Id.run do
   let mut pre : List (Var × Place.TL × Expr) := []
   let mut n := st.next
   for x in sm do
    pre := pre ++ [(n, Place.TL.natWord .usize, Expr.natSmall .usize (Operand.of x))]
    n := n + 1
   for (x, k) in flds do
    pre := pre ++ [(n, .stated .natTy .obj, Expr.proj (.obj k) (Operand.of x)), (n + 1, Place.TL.natWord .usize, Expr.natSmall .usize (Operand.of n))]
    n := n + 2
   return pre
  { decl := { d with body := wrap pre b }, log := st.log, selfCalls := st.selfCalls
    ents := ents.filter (fun e => e matches .col .. | .gseed .. || st.selfCtxs.all fun (cc, xs) => e.holds cc xs)
    selfArgs := st.selfCtxs.map (·.2), calls := st.calls, tally := st.tally }

private def run (d : Decl) (seed : List (Var × Nat)) (lows : List (Var × Nat)) (ents : List Entry) : A Run := do
  let m ← get
  let k : RunKey := ⟨seed, lows, ents, d⟩
  match m.runs[k]? with
  | some r => pure r
  | none =>
    let r := analyse m.env d seed lows ents
    modify fun m => { m with runs := m.runs.insert k r }
    pure r

def solve (d : Decl) (seed : List (Var × Nat)) (lows : List (Var × Nat)) (ents : List Entry) : A Run :=
  let step (s : List Entry × Option Run) : A (Fix.Step (List Entry × Option Run)) := do
    let r ← run d seed lows s.1
    pure (if r.ents == s.1 then .stop (s.1, some r) else .next (r.ents, none))
  do match ← Fix.iterateM step (ents.length + 1) (ents, none) with
    | .converged (_, some r) => pure r
    | .converged (_, none) | .fuelOut _ => pure { decl := d, log := #[], selfCalls := #[], ents := [], selfArgs := [], calls := #[], tally := {} }

def solveOnce (env : Env) (d : Decl) (seed : List (Var × Nat) := []) (lows : List (Var × Nat) := []) (ents : List Entry := []) : Run :=
  Id.run ((solve d seed lows ents).run' (Memo.new env))

private def projs (c : Code) : List (Var × Nat) := c.collect fun
  | .let _ _ _ (.proj (.obj i) s) _ => [(s, i)]
  | _ => []

private def cased (c : Code) : List Var := c.collect fun
  | .cases x alts d => if alts.length + (d.map fun _ => 1).getD 0 > 1 then [x.var] else []
  | _ => []

private def loopUses (self : Lean.Name) (env : List (JoinId × Bool)) (c : Code) : List Var × Bool := Code.walk (fun (env : List (JoinId × Bool)) _ fc => match fc with
  | .let x t ct e k =>
    let (u, r) := k env
    ((if r then natUses (.let x t ct e .unreachable) else []) ++ u, r || (match e with | .call g _ => g == self | _ => false))
  | .jp j _ _ b k =>
    let (ub, rb) := b env
    let (uk, rk) := k ((j, rb) :: env)
    (ub ++ uk, rk)
  | .jmp j _ => ([], (env.lookup j).getD false)
  | .cases _ alts d => (alts.map (·.2) ++ d.toList).foldl (init := ([], false)) fun pa c =>
    let (u', r') := c env
    (pa.1 ++ u', pa.2 || r')
  | .inc _ _ k | .dec _ k => k env
  | .ret .. | .unreachable .. => ([], false)) env c

private def arithUses (c : Code) : List Var := c.collect fun
  | .let _ _ _ (.prim g xs) _ => if (natArith? g).isSome then xs.map (·.var) else []
  | _ => []

private def arithDefs (c : Code) : List Var := c.collect fun
  | .let x _ _ (.prim g _) _ => if (natArith? g).isSome then [x] else []
  | _ => []

private def recurses (d : Decl) (c : Code) : Bool := c.any fun
  | .let x _ _ (.call g _) k => (g == d.name && (match k with | .ret y => y.var != x | _ => true)) || d.madeAs .fast == some g
  | _ => false

private def arrayWrites (c : Code) : Bool := c.any fun
  | .let _ _ _ (.prim g _) _ => (Prim.op? g).any PrimOp.writesArray
  | .let _ _ _ (.op (.arr op _) _) _ => op.writes
  | _ => catchall% false

def choose (d : Decl) (seed : List (Var × Nat)) (lows : List (Var × Nat)) (gb : Nat := 0) : A (List Entry) := do
  let sums := (← get).env.sums
  let pos := List.range d.formals.length
  let calls := (← run d seed lows []).selfArgs
  let cs := cased d.body
  let ps := (projs d.body).filter (fun (s, _) => d.params.any (·.1 == s) && !cs.contains s) |> dedup
  let rels := ps.flatMap fun (s, k) => match d.formals.findIdx? (·.x == s) with
    | some p => (pos.filter (· != p)).map (Entry.rel p k) | none => []
  let nat := natVars d.body
  let les := (pos.flatMap fun p => (pos.filter (· != p)).map (Entry.le p)).filter fun
    | .le p j => nat.contains d.formals[p]!.x && nat.contains d.formals[j]!.x
    | _ => false
  let lowers := pos.filter (fun i => calls.all fun xs => xs[i]? == some (d.formals[i]!.x)) |>.map (Entry.lower · 1)
  let cols := if sums.2.2 then colCands d else []
  let uses := (loopUses d.name [] d.body).1
  let ar := arithUses d.body
  let ad := arithDefs d.body
  let aw := arrayWrites d.body
  let boxed := fun (p : Nat) => aw && calls.any fun xs => !xs[p]?.any fun y => y == d.formals[p]!.x || ad.contains y
  let gs := if gb == 0 || recurses d d.body then [] else
    (pos.filter fun p => nat.contains d.formals[p]!.x && !seed.any (·.1 == d.formals[p]!.x) && !boxed p).map (Entry.gseed · gb) ++
    ((loads d.body).filter fun x => uses.contains x && ar.contains x).map (Entry.gload · gb)
  let cols := cols ++ gs
  if calls.isEmpty || (rels ++ les ++ cols).isEmpty then return []
  let r0 ← solve d seed lows (rels ++ les ++ lowers ++ cols)
  let s0 := r0.ents.mergeSort (fun a b => compare a b != .gt)
  let mut cur := s0
  let mut curK := r0.tally.kept
  let first := fun (e : Entry) => e matches .gload .. || (aw && e matches .gseed ..)
  for e in s0.filter first ++ s0.filter (!first ·) do
    let r ← solve d seed lows (cur.filter (· != e))
    if r.tally.kept ≤ curK then cur := r.ents; curK := r.tally.kept
  for e in cur do
    if let .gload x b := e then
      let bits := (← get).env.bits
      if b < smallMaxOn bits then
        let r ← solve d seed lows (cur.map fun e' => if e' == e then Entry.gload x (smallMaxOn bits) else e')
        if r.tally.kept ≤ curK then cur := r.ents; curK := r.tally.kept
  let r ← solve d seed lows cur
  let base ← solve d seed lows []
  return if base.tally.kept ≤ r.tally.kept then [] else r.ents

def program (bits : Nat) (p : Program) (seeds : List (Lean.Name × List (Var × Nat))) (lows : List (Lean.Name × List (Var × Nat)) := [])
    (clones : List (Lean.Name × Lean.Name × List (Nat × Nat) × List Entry) := [])
    (entries : List (Lean.Name × List Entry) := []) (cols := true) (exts : List ExtFn := []) (tag := true) (quiet : Lean.Name → Bool := fun _ => false) : Program × Array String :=
  let (p, accesses) := if tag then Bounds.lower p exts else (p, #[])
  let cm := clones.foldl (fun m (g, g', s, e) => m.insert g (g', s, e)) {}
  let sm := summaries bits p cols
  let bb := Fresh.byBase p.decls
  let slowOf (b : Lean.Name) : Lean.Name := bb.getD (b, Made.slow) (slowName b)
  let env : Env := { bits, clones := cm, sums := sm, slowOf, tag, quiet }
  let rs := p.decls.map fun (d : Decl) =>
    let seed := (seeds.lookup d.name).getD []
    let r := solveOnce env d seed ((lows.lookup d.name).getD []) ((entries.lookup d.name).getD [])
    let extra := if (d.madeAs .fast).isNone then [] else
      r.ents.filterMap fun | Entry.gseed i b => some (i, b) | _ => none
    let formals := r.decl.formals.zipIdx.map fun (p, i) => { p with bound := seed.lookup p.x <|> extra.lookup i }
    ({ r.decl with formals }, r.log)
  let decls := rs.map (·.1)
  ((p.withDecls decls).addUsedExtDefaults (exts.filter fun e => introduced.contains e.name), rs.foldl (fun l r => l ++ r.2) accesses)

private def declCalls (d : Decl) (seed : List (Var × Nat)) (lows : List (Var × Nat)) (ents : List Entry) :
    A (Decl × Array (Lean.Name × List (Option Nat))) := do
  let step (s : List Entry × Option Run) : A (Fix.Step (List Entry × Option Run)) := do
    let r ← run d seed lows s.1
    pure (if r.ents == s.1 then .stop (s.1, some r) else .next (r.ents, none))
  match ← Fix.iterateM step (ents.length + 1) (ents, none) with
  | .converged (_, some r) => pure (r.decl, r.calls)
  | .converged (_, none) | .fuelOut _ =>
    let r ← run d seed lows []
    pure (r.decl, r.calls)

def primVars (c : Code) : List Var := c.collect fun
  | .let x _ _ e _ => if e matches .prim .. | .op (.late _) _ | .op (.fuse _) _ | .op (.lb _) _ | .op (.drop _) _ | .op (.cat _) _ | .op (.excl _) _ | .op (.clo _) _ then [x] else []
  | _ => []

private abbrev NbWork := List (Lean.Name × Lean.Name × List (Option Nat))
private abbrev NbOut := List (Lean.Name × Lean.Name × List Var × List Nat)

def nbKept (bits : Nat) (p : Program) (seeds : List (Lean.Name × List (Var × Nat))) (lows : List (Lean.Name × List (Var × Nat)))
    (clones : List (Lean.Name × Lean.Name × List (Nat × Nat) × List Entry)) (entries : List (Lean.Name × List Entry))
    (cols : Bool) (roots : List Lean.Name) (stop : Lean.Name → Bool := fun _ => false) (quiet : Lean.Name → Bool := fun _ => false) : List (Lean.Name × Lean.Name × List Var × List Nat) :=
  let cm := clones.foldl (fun m (g, g', s, e) => m.insert g (g', s, e)) {}
  let sm := summaries bits p cols
  let bb := Fresh.byBase p.decls
  let slowOf (b : Lean.Name) : Lean.Name := bb.getD (b, Made.slow) (slowName b)
  let start : NbWork := roots.filterMap fun r => (p.decl? r).map fun d => (r, r, d.params.map fun _ => none)
  let step (s : NbWork × NbOut) : A (Fix.Step (NbWork × NbOut)) := do
    let as := s.1
    let mut as' := as
    let mut out : NbOut := []
    for (f, r, bs) in as do
      let some d := p.decl? f | continue
      let own := (seeds.lookup f).getD []
      let asm := (d.params.zip bs).filterMap fun ((x, t), b) => if t.lay matches .obj then b.map (x, ·) else none
      let seed := (own.map fun (x, b) => (x, min b ((asm.lookup x).getD b))) ++ asm.filter fun (x, _) => !own.any (·.1 == x)
      let (d', cs) ← declCalls d seed ((lows.lookup f).getD []) ((entries.lookup f).getD [])
      out := out ++ [(f, r, primVars d'.body, d.params.zipIdx.filterMap fun ((x, _), i) => if seed.any (fun (y, b) => y == x && b ≤ smallMaxOn bits) then some i else none)]
      for (g, xs) in cs do
        if roots.contains g || stop g || !p.declMap.contains g then continue
        let xs := xs.map fun b => b.filter (· ≤ smallMaxOn bits)
        as' := match as'.find? (·.1 == g) with
          | none => as' ++ [(g, r, xs)]
          | some (_, _, cur) =>
            let w := (cur.zip xs).map fun
              | (some c, some m) => if m ≤ c then some c else some (smallMaxOn bits)
              | _ => none
            as'.map fun e => if e.1 == g then (g, e.2.1, w) else e
    return if as' == as then .stop (as, out) else .next (as', out)
  match Id.run ((Fix.iterateM step (p.decls.foldl (fun n d => n + 3 * d.formals.length + 1) 2) (start, [])).run' (Memo.new { bits, clones := cm, sums := sm, slowOf, quiet })) with
  | .converged s | .fuelOut s => s.2

structure Seeds where
  seeds : List (Lean.Name × List (Var × Nat) × List (Var × Nat)) := []
  clones : List (Lean.Name × Lean.Name × List (Nat × Nat) × List Entry) := []
  entries : List (Lean.Name × List Entry) := []
  deriving Inhabited

structure In where
  seeds : Seeds

end Hpl.Narrow

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure VersionP where
  index : PassCache.Facts.Index
  word : Nat
  vexts : List ExtFn
  gates : Gates

def narrow : Pass Narrow.In Program {} phN :=
  let ks : List Knob := [.narrow, .smallwords]
  { name := "narrow"
    off := { decls := [] }
    Params := VersionP
    params c _ := { index := c.facts.index, word := c.flags.word, vexts := c.pre.vexts, gates := gates ks c }
    finish := .snapS
    run := fun prm i versioned => do
      let off := prm.gates.off
      let v := i.seeds
      let q := Extract.Quiet.of prm.index versioned
      let quiet := q.pure
      let out ← logged (if off .narrow then Narrow.program prm.word versioned [] [] [] [] (cols := false) (exts := prm.vexts) (tag := false) (quiet := quiet)
        else Narrow.program prm.word versioned (v.seeds.map fun (n, s, _) => (n, s)) (v.seeds.map fun (n, _, l) => (n, l)) v.clones v.entries
          (cols := !off .smallwords) (exts := prm.vexts) (quiet := quiet))
      return (.out out, versioned) }

end Hpl.Pipeline.Passes
