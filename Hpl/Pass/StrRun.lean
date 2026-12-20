module

public import Hpl.Pass.PassM
import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Hpl.Front.Par
import Hpl.Pass.Sink
import Hpl.Spec.Fuse
import Hpl.Front.WalkP
import Gear.Dedup
public import Hpl.Front.Codec
open Gear

public section

namespace Hpl.StrRun

open Std (HashMap HashSet)

def gets : List Lean.Name := [`String.decodeChar, `String.Pos.Raw.get, `String.Pos.Raw.get']
def nexts : List Lean.Name := [`String.Pos.next, `String.Pos.Raw.next, `String.Pos.Raw.next']

def strReads : List Lean.Name :=
  [`String.utf8ByteSize, `String.length, `String.getUTF8Byte] ++ gets ++ nexts

def introduced : List Lean.Name :=
  Prim.namesOf [.str .byteSize, .num .nat .decLt, .num .nat .decEq, .str .getByte, .num .u8 .decLt, .conv .u8 .u32, .num .nat .add, .str .extract, .str .append]

inductive Iter where
  | cell (x : Var) (t : Place.TL) (i : Nat) (cidx size usize ssize : Nat) (sl0 sl1 : Slot)
  | split (i : Nat)

structure Site where
  r : Var
  acc : Operand
  ai : Nat
  push : Var
  c : Operand
  s : Var
  p : Var
  q : Var
  arg : Var
  iter : Iter

abbrev Env := HashMap Var Expr

def primArgs? (env : Env) (x : Var) (p : Lean.Name → Bool) : Option (List Operand) :=
  match env[x]? with
  | some (.prim f xs) => if p f then some xs else none
  | _ => none

def isProj (env : Env) (y : Var) (sl : Slot) (x : Var) : Bool :=
  match env[y]? with
  | some (.proj sl' x') => sl' == sl && x'.var == x
  | _ => false

def site? (d : Decl) (env : Env) (r : Var) (args : List Operand) : Option Site := do
  let ps := d.formals.map (·.x)
  guard (ps.length == args.length)
  let changed := (List.range ps.length).filter fun i => args[i]!.var != ps[i]!
  let ai ← changed.find? fun i => match primArgs? env args[i]!.var (Prim.strOp? · == some .push) with
    | some [a, _] => a.var == ps[i]!
    | _ => false
  let push := args[ai]!.var
  let [acc, c] ← primArgs? env push (Prim.strOp? · == some .push) | none
  let s :: p :: _ ← primArgs? env c.var gets.contains | none
  let s := s.var
  let p := p.var
  let rest := changed.erase ai
  let [ii] := rest | none
  let a := args[ii]!.var
  match env[a]? with
  | some (.ctor cidx size us ss [(sl0, s'), (sl1, q)]) =>
    let (x, t) ← d.params[ii]?
    guard (s'.var == s && size == 2 && us == 0 && ss == 0)
    guard (isProj env s sl0 x && isProj env p sl1 x)
    let s2 :: p2 :: _ ← primArgs? env q.var nexts.contains | none
    guard (s2.var == s && p2.var == p)
    return { r, acc, ai, push, c, s, p, q := q.var, arg := a, iter := .cell x t ii cidx size us ss sl0 sl1 }
  | _ =>
    guard (ps[ii]! == p && ps.contains s)
    let s2 :: p2 :: _ ← primArgs? env a nexts.contains | none
    guard (s2.var == s && p2.var == p)
    return { r, acc, ai, push, c, s, p, q := a, arg := a, iter := .split ii }

def sites (d : Decl) (env : Env) (c : Code) : List Site := Code.walkP (ρ := Env) (fun env _ fc => match fc with
  | .let x _ _ (.call g args) (.ret y, _) =>
    if g == d.name && y.var == x then (site? d env x args).toList else []
  | .let x _ _ e (_, k) => k (env.insert x e)
  | .jp _ _ _ (_, b) (_, k) => b env ++ k env
  | .cases _ alts dflt => alts.flatMap (·.2.2 env) ++ (dflt.map (·.2 env)).getD []
  | .inc _ _ (_, k) | .dec _ (_, k) => k env
  | .jmp .. | .ret _ | .unreachable => []) env c

def pushesRead (d : Decl) (env : Env) (c : Code) : Bool := Code.walkP (ρ := Env) (fun env _ fc => match fc with
  | .let x _ _ (.call g args) (.ret y, _) =>
    g == d.name && y.var == x && args.any fun a => match primArgs? env a.var (Prim.strOp? · == some .push) with
      | some [_, c] => (primArgs? env c.var gets.contains).isSome
      | _ => false
  | .let x _ _ e (_, k) => k (env.insert x e)
  | .jp _ _ _ (_, b) (_, k) => b env || k env
  | .cases _ alts dflt => alts.any (·.2.2 env) || dflt.any (·.2 env)
  | .inc _ _ (_, k) | .dec _ (_, k) => k env
  | .jmp .. | .ret _ | .unreachable => false) env c

def reaches (r : Var) (c : Code) : Bool := c.any fun
  | .let x _ _ _ _ => x == r
  | _ => false

def reads (c : Code) : List Var := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let _ _ _ e k => Expr.vars e ++ k ()
  | .jp _ ps _ b k => (b ()).filter (fun v => !ps.any (·.1 == v)) ++ k ()
  | .jmp _ xs => xs.map (·.var)
  | .cases x alts dflt => x.var :: alts.flatMap (·.2 ()) ++ (dflt.map (· ())).getD []
  | .ret x => [x.var]
  | .inc x _ k | .dec x k => x :: k ()
  | .unreachable => []) () c

structure Ctx where
  site : Site
  tp : HashSet Lean.Name
  byte : Var
  recur : Code
  cut : List JoinId := []
  live : List JoinId := []

def scanBody (cx : Ctx) (c : Code) : Except String Code := Code.walkP (ρ := Ctx) (fun cx _ fc =>
  let on (a : Code) : Bool := reaches cx.site.r a || a.any fun | .jmp j _ => cx.live.contains j | _ => false
  let go (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) (k : Except String Code) : Except String Code := do
    if x == cx.site.c then return .let x t false (.prim `UInt8.toUInt32 [Operand.of cx.byte]) (← k)
    unless Fuse.totalExpr cx.tp e do
      throw s!"x_{x} on the path to the tail call may not be total ({match e with | .prim f _ | .call f _ => toString f | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => "an expression"})"
    return .let x t ct e (← k)
  match fc with
  | .let x t ct e (_, k) =>
    if x == cx.site.r then pure cx.recur
    else if x == cx.site.push || x == cx.site.q || x == cx.site.arg then k cx
    else match cx.site.iter, e with
      | .cell .., _ => if x == cx.site.s || x == cx.site.p then k cx else go x t ct e (k cx)
      | _, _ => go x t ct e (k cx)
  | .jp j ps jc (b0, b) (_, k) => do
    if reaches cx.site.r b0 then
      let cx := { cx with live := j :: cx.live }
      return .jp j ps jc (← b cx) (← k cx)
    else k { cx with cut := j :: cx.cut }
  | .cases x alts dflt => do
    if let .cell cx' .. := cx.site.iter then
      if x.var == cx' then
        let [(_, (_, a))] := alts | throw "the iterator has more than one constructor"
        return ← a cx
    let alts ← alts.mapM fun pa => do
      if on pa.2.1 then return (pa.1, ← pa.2.2 cx) else return (pa.1, .ret (Operand.of cx.site.p))
    let dflt ← match dflt with
      | some (a0, a) => some <$> (if on a0 then a cx else pure (.ret (Operand.of cx.site.p)))
      | none => pure none
    return .cases x alts dflt
  | .inc _ _ (_, k) | .dec _ (_, k) => k cx
  | .jmp j xs => if cx.live.contains j then pure (.jmp j xs) else throw "internal: the path ends before the tail call"
  | .ret _ | .unreachable => throw "internal: the path ends before the tail call") cx c

def cutJumps (cut : List JoinId) (stop : Code) (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { jmp := fun _ j xs => if cut.contains j then stop else .jmp j xs }) () c

def jpsOff (r : Var) (c : Code) : List JoinId := c.collect fun
  | .jp j _ _ b _ => if reaches r b then [] else [j]
  | _ => []

def rewriteAt (site : Site) (rewrite : Bool → List Operand → Operand → Code) (c : Code) : Code := Code.walkP (ρ := Unit) (fun _ c fc => match fc with
  | .let x t ct e (.let r _ ct2 (.call _ args) (.ret y), k) =>
    if x == site.push && r == site.r && y.var == r then rewrite ct2 args y
    else .let x t ct e (k ())
  | .let x t ct e (_, k) => .let x t ct e (k ())
  | .jp j ps jc (_, b) (_, k) => .jp j ps jc (b ()) (k ())
  | .cases x alts dflt => .cases x (alts.map fun pa => (pa.1, pa.2.2 ())) (dflt.map (·.2 ()))
  | .inc x n (_, k) => .inc x n (k ())
  | .dec x (_, k) => .dec x (k ())
  | .jmp .. | .ret .. | .unreachable => c) () c

def build (d : Decl) (site : Site) (name : Lean.Name) (exts : HashMap Lean.Name ExtFn) (tp : HashSet Lean.Name) : Except String (Decl × Decl) := do
  let ty (f : Lean.Name) : Except String Ty := match exts[f]?.map (·.ret) with
    | some t => pure t
    | none => throw s!"no C entry for {f}"
  let natAt (t : Ty) : Place.TL := if t == .obj then .nat else .stated ((t.bound?.map (.bounded · .natTy)).getD .natTy) t
  let n0 := Decl.firstVar d
  let (sz, lt, er, b, k80, ok, one, q1, rr) := (n0, n0 + 1, n0 + 2, n0 + 3, n0 + 4, n0 + 5, n0 + 6, n0 + 7, n0 + 8)
  let pTys := d.params
  let tyP (v : Var) : Option Place.TL := (pTys.find? (·.1 == v)).map (·.2)
  if let .split _ := site.iter then
    unless (tyP site.s).map (·.lay) == some .obj && (tyP site.p).map (·.lay) == some .obj do throw "the string or position parameter is not an object"
  let stop := Code.ret (Operand.of site.p)
  let mk (extras : List Var) : Except String Code :=
    let recur := Code.let one Place.TL.nat false (.lit (.nat 1)) (.let q1 Place.TL.nat false (.prim `Nat.add [Operand.of site.p, Operand.of one])
      (.let rr Place.TL.nat false (.call name ((site.s :: q1 :: extras).map Operand.of)) (.ret (Operand.of rr))))
    (scanBody { site, tp, byte := b, recur } d.body).map fun body => cutJumps (jpsOff site.r d.body) stop body
  let body0 ← mk []
  let bound := site.s :: site.p :: b :: (Code.binders body0).map (·.1)
  let free := (reads body0).filter (!bound.contains ·) |> dedup
  let ps := d.formals.map (·.x)
  let accX := site.acc
  let iterX := match site.iter with | .cell x .. => some x | .split _ => none
  unless free.all fun v => ps.contains v && v != accX && some v != iterX do
    throw s!"the tests read {", ".intercalate (free.filter (fun v => !ps.contains v || v == accX || some v == iterX) |>.map (s!"x_{·}"))}, which the scan does not have"
  let captures := d.params.filter (fun (x, _) => free.contains x)
  let extras := captures.map (·.1)
  let body1 ← mk extras
  let body1 := (Code.dce (fun _ e => Fuse.totalExpr tp e) body1).1
  let tB ← ty `String.getUTF8Byte
  let body := Code.let sz (natAt (← ty `String.utf8ByteSize)) false (.prim `String.utf8ByteSize [Operand.of site.s])
    (.let lt (.stated .boolTy (← ty `Nat.decLt)) false (.prim `Nat.decLt [Operand.of site.p, Operand.of sz])
      (.cases (Operand.of lt) [(0, stop), (1,
        .let er (.erased) false (.lit .erased) (.let b (.stated .u8Ty tB) false (.prim `String.getUTF8Byte [Operand.of site.s, Operand.of site.p, Operand.of er])
          (.let k80 (.stated .u8Ty tB) false (.lit (.int tB 128)) (.let ok (.stated .boolTy (← ty `UInt8.decLt)) false (.prim `UInt8.decLt [Operand.of b, Operand.of k80])
            (.cases (Operand.of ok) [(0, stop), (1, body1)] none)))))] none))
  let scan : Decl := { name, made := (d.name, .strRun) :: d.made, formals := { x := site.s, tl := .string } :: { x := site.p, tl := .nat } :: captures.map (fun (x, t) => { x, tl := { t with facts := { t.facts with nat := false } } }), ret := Place.TL.nat, body,
                       internal := true }
  let n1 := n0 + 9
  let (p1, eq, a2, i2, r2, ex) := (n1, n1 + 1, n1 + 2, n1 + 3, n1 + 4, n1 + 5)
  let tEq ← ty `Nat.decEq
  let pushE := Expr.prim `String.push [site.acc, site.c]
  let rewrite (ct : Bool) (args : List Operand) (y : Operand) : Code :=
    let orig := Code.let site.push .string false pushE (.let site.r d.ret ct (.call d.name args) (.ret y))
    let args := args.set site.ai (Operand.of a2)
    let call := fun (args : List Operand) => Code.let r2 (d.ret.produced d.ret.lay) false (.call d.name args) (.ret (Operand.of r2))
    let run := Code.let ex .string false (.prim `String.Pos.Raw.extract [Operand.of site.s, Operand.of site.p, Operand.of p1]) <| .let a2 .string false (.prim `String.append [site.acc, Operand.of ex])
      (match site.iter with
        | .cell _ t i cidx size us ss sl0 sl1 => .let i2 { key := t.key, ty := t.ty, lay := .obj } false (.ctor cidx size us ss [(sl0, Operand.of site.s), (sl1, Operand.of p1)]) (call (args.set i (Operand.of i2)))
        | .split i => call (args.set i (Operand.of p1)))
    .let p1 Place.TL.nat false (.call name ((site.s :: site.p :: extras).map Operand.of)) (.let eq (.stated .boolTy tEq) false (.prim `Nat.decEq [Operand.of p1, Operand.of site.p])
      (.cases (Operand.of eq) [(0, run), (1, orig)] none))
  let tot (_ : Place.TL) (e : Expr) : Option (List Var) := if Fuse.totalExpr tp e then some [] else none
  let (sunk, n2) := (Sink.walk (Sink.float .enter (fun x _ _ => x == site.push) (fun _ _ => true) tot fun _ => true) d.body).run (n1 + 6)
  if n2 != n1 + 6 || Version.mentions site.push (rewriteAt site (fun _ _ _ => .unreachable) sunk) then throw "the push is read before the tail call"
  let body := rewriteAt site rewrite sunk
  let body := match site.iter with
    | .cell .. => (Sink.walk (Sink.float .enter (fun x _ _ => x == site.arg) (fun _ _ => false) tot fun _ => true) body).run' n2
    | .split _ => body
  return (scan, { d with body })

def program (ix : PassCache.Facts.Index) (modes : Bool) (p : Program) (exts : List ExtFn) : Program × Array String := Id.run do
  let total := ix.total
  let extended := p.addExtDefaults exts
  let tp := strReads.foldl (·.insert ·) (Fuse.totalPrims extended.exts total)
  let mut used := Fresh.used p
  let mut decls := #[]
  let mut log := #[]
  let mut made := false
  for d in p.decls do
    if d.keepsCode modes || !pushesRead d {} d.body then decls := decls.push d; continue
    match sites d {} d.body with
    | [site] =>
      let name := Fresh.pick used (Made.strRun.name d.name)
      match build d site name extended.extMap tp with
      | .ok (scan, d') =>
        used := used.insert name
        decls := decls.push d' |>.push scan
        log := log.push s!"strrun\t{d.name}\tx_{site.r}\tscan={name}"
        made := true
      | .error why => decls := decls.push d; log := log.push s!"strrun\t{d.name}\t-\tkept\t{why}"
    | [] => decls := decls.push d; log := log.push s!"strrun\t{d.name}\t-\tkept\tno tail call pushes the character at the iterator and passes the next position, the other arguments unchanged"
    | _ => decls := decls.push d; log := log.push s!"strrun\t{d.name}\t-\tkept\tmore than one such tail call"
  if !made then return (p, log)
  return (extended.withDecls decls.toList, log)

end Hpl.StrRun

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def strrunPass : Pass Unit Unit {} {} where
  name := "strrun-pass"
  label := "strrun"
  Params := List ExtFn × PassCache.Facts.Index × Gates
  params c _ := (c.pre.sexts, c.facts.index, gates [.unique] c)
  enabled c := !c.flags.off .strrun
  run := fun (sexts, ix, g) _ p => do return (.out (← logged (StrRun.program ix (!g.off .unique) p sexts)), ())

end Hpl.Pipeline.Passes
