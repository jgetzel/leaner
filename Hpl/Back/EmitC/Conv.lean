module

public import Hpl.Spec.C
public import Hpl.Front.IR.ImagePlan
public import Hpl.Back.C
import Hpl.Back.EmitC.Names

public section

open Lean

namespace Hpl.EmitC

def Gen.member (t : Ty) (i : Nat) : String :=
  (t.cAbi?.bind fun a => a.members[i]?.map (·.1)).getD s!"f{i}"

open Gen

namespace Kit

def refPaths (e : C.Expr) : Ty → List C.Expr
  | .obj | .int | .arr _ | .adt _ => [e]
  | .struct _ { fields := fs, .. } => fs.zipIdx.flatMap fun q => refPaths (.member e s!"f{q.2}") q.1.2
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .sum _ | .u128 => []

def vr (x : String) : C.Expr := .var x
def nm (k : Nat) : C.Expr := decE k
def cl (f : String) (as : List C.Expr) : C.Expr := .call (.var f) as
def cs (f : String) (as : List C.Expr) : C.Stmt := cst f as
def hs (f : String) (as : List C.Expr) : C.Stmt := .call none (.fn f) as
def bo : C.Ty := .named "b_lean_obj_arg"
def sta : C.Link := { scope := .static }
def sinl : C.Link := { scope := .static, inl := .hint }
def fnT (l : C.Link) (ret : C.Ty) (sym : String) (ps : List (C.Ty × String)) (body : List C.Stmt) (locals : List (C.Ty × String) := []) : C.Top :=
  .item (.fn { link := l, ret, sym, params := ps, locals, body })
def seqS (pre : List C.Stmt) (s : C.Stmt) : C.Stmt := if pre.isEmpty then s else .block (pre ++ [s])
def forUp (x : String) (t : C.Ty) (hi : C.Expr) (body : C.Stmt) : C.Stmt :=
  .forLoop [.decl t x (nm 0)] (.bin .lt (vr x) hi) [.assign x (.bin .add (vr x) (nm 1))] body
def opEq (op : C.BinOp) (l r : C.Expr) : C.Stmt := .set l (.bin op l (r.asRightOperand op))
def isSc (e : C.Expr) : C.Expr := .rd .isScalar [e]
def unb (e : C.Expr) : C.Expr := .rd .unbox [e]
def bx (e : C.Expr) : C.Expr := .rd .box [e]
def isEx (e : C.Expr) : C.Expr := pcall .isExclusive [e]
def incS (e : C.Expr) : C.Stmt := .call none (.fx .inc) [e]
def decS (e : C.Expr) : C.Stmt := .call none (.fx .dec) [e]
def ctorGetE (o : C.Expr) (j : Nat) : C.Expr := .rd .ctorGet [o, decE j]
def keyE (t : Ty) : C.Expr := .lit (.u64 (tyKey t).toNat)
def allE : C.Expr := .compl (.cast .u64 (nm 0))
def otherE (a : C.Expr) : C.Expr := .arrow a "m_other"
def cvHit (o k : C.Expr) : C.Stmt :=
  .block [.decl .obj "c_" (cl "hpl_cv_get" [o, k]), .when (vr "c_") (.block [incS (vr "c_"), .ret (vr "c_")])]
def cvPut (o k r : C.Expr) : C.Stmt := .when (.not (isEx o)) (cs "hpl_cv_put" [o, k, r])
def cvScope (on : Bool) (body : List C.Stmt) : List C.Stmt := if on then cs "hpl_cv_enter" [] :: body ++ [cs "hpl_cv_leave" []] else body
def ifLinear (test : String) (src dst : C.Expr) : C.Stmt := .when (cl test [src]) (cs "lean_mark_linear_core" [dst])
def ptrE (base : C.Expr) (p : String) : C.Expr := ((p.splitOn ".").filter (!·.isEmpty)).foldl .member base
def setX (px : List C.Stmt × C.Expr) (l : C.Expr) : List C.Stmt := px.1 ++ [.set l px.2]
def lors : List C.Expr → C.Expr
  | [] => nm 0
  | e :: es => es.foldl (.bin .lor) e

end Kit

open Kit

def getSlotE (s : Slot) (o : C.Expr) : C.Expr :=
  match s with
  | .obj i => .rd .ctorGet [o, decE i]
  | .usize i => .rd .ctorGetUsize [o, decE i]
  | .scalar w off t@(.struct ..) => .paren (.deref (.cast (.ptr (.named (tyName t))) (.paren (plusOffsetE (.cast (.ptr .char) (pcall .ctorObjCptr [o])) w off))))
  | .scalar w off t => match scalarTyC t with
    | some ct => .rd (.ctorGetScalar ct) [o, offsetE w off]
    | none => pcall (.ctorGetScalar t) [o, offsetE w off]

def setSlotS (s : Slot) (o v : C.Expr) : C.Stmt :=
  match s with
  | .obj i => .call none (.fx .ctorSet) [o, decE i, v]
  | .usize i => .call none (.fx .ctorSetUsize) [o, decE i, v]
  | .scalar _ _ (.struct ..) => .set (getSlotE s o) v
  | .scalar w off t => match scalarTyC t with
    | some ct => .call none (.fx (.ctorSetScalar ct)) [o, offsetE w off, v]
    | none => cst s!"lean_ctor_set_{scalarSuffix t}" [o, offsetE w off, v]

namespace ArrOp

inductive Op where
  | box | unbox | boxm | unboxm
  | excl | ensure
  | rd | wr | cp | ld | init | st | grow
  | oobD | getOob
  | aop (o : AOp) (u : Bool)
  | uswap (u : Bool)
  | getBangP
  deriving BEq, Repr, Inhabited

def aopName : AOp → String
  | .size => "size" | .usize => "usize" | .get! => "get_bang" | .get => "get" | .uget => "uget"
  | .set! => "set_bang" | .set => "set" | .uset => "uset" | .push => "push" | .pop => "pop"
  | .swap => "swap" | .swapIfInBounds => "swap_if" | .replicate => "replicate" | .mkEmpty => "mk_empty"
  | .append => "append" | .reverse => "reverse" | .shrink => "shrink" | .extract => "extract"
  | .ugetBor => "uget_b" | .getBor => "get_b" | .getBor! => "get_bang_b" | .small _ => "small"

def Op.suffix : Op → String
  | .box => "box" | .unbox => "unbox" | .boxm => "boxm" | .unboxm => "unboxm"
  | .excl => "excl" | .ensure => "ensure"
  | .rd => "rd" | .wr => "wr" | .cp => "cp" | .ld => "ld" | .init => "init" | .st => "st" | .grow => "grow"
  | .oobD => "oob_d" | .getOob => "get_oob"
  | .aop o u => aopName o ++ (if u then "_u" else "")
  | .uswap u => "uswap" ++ (if u then "_u" else "")
  | .getBangP => "get_bang_p"

structure Env where
  t : Ty
  e : Ty
  place : Ty.ArrPlace
  wordBytes : Nat

def Env.of? (lay : Gear.Layout.Data) (t : Ty) : Option Env := t.arrPlace?.map fun (p, e) => { t, e, place := p, wordBytes := lay.word }

def Env.sym (env : Env) (o : Op) : String := s!"{tyName env.t}_{o.suffix}"

def Env.masked (env : Env) : Bool :=
  match env.place, env.e with
  | .fixed _, _ => false
  | .ptr, .struct _ { fields := fs, .. } | .contig, .struct _ { fields := fs, .. } | .planar, .struct _ { fields := fs, .. } | .strided _, .struct _ { fields := fs, .. } => decide (fs.length <= 64)
  | .ptr, _ | .contig, _ | .planar, _ | .strided _, _ => false

def Env.scalar (env : Env) : Bool := env.e matches .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32

def count (p : Ty.ArrPlace) (a : C.Expr) : C.Expr :=
  match p with
  | .strided k => .bin .div (pcall .arraySize [a]) (nm k)
  | .ptr => pcall .arraySize [a]
  | .contig | .planar => pcall .sarraySize [a]
  | .fixed k => nm k

end ArrOp

namespace Conv

abbrev Dir := ImagePlan.Dir

inductive Mode where
  | copy | move | nested | nestedMove
  deriving BEq, Inhabited

def dirWord : Dir → String
  | .box => "box" | .unbox => "unbox"

def Mode.sfx : Mode → String
  | .copy => "" | .move => "m" | .nested => "in" | .nestedMove => "min"

def Mode.inner : Mode → Mode
  | .copy | .nested => .nested
  | .move | .nestedMove => .nestedMove

def Mode.top : Mode → Mode
  | .copy | .nested => .copy
  | .move | .nestedMove => .move

def Mode.owns (m : Mode) : Bool := m matches .move | .nestedMove

def entry (t : Ty) (d : Dir) (m : Mode) : String :=
  s!"{if t == .int then "hpl_i" else tyName t}_{dirWord d}{m.sfx}"

def slotEntry (t : Ty) (d : Dir) (m : Mode) : String := s!"{tyName t}_{dirWord d}{m.sfx}_s"

def entryIn (slot : Bool) (t : Ty) (d : Dir) (m : Mode) : String :=
  if Ty.leg {} slot t == .slotBox then slotEntry t d m else entry t d m

def scalarOp (d : Dir) (t : Ty) : String :=
  match d with
  | .box => boxOp t
  | .unbox => unboxOp t

def child (a : ImagePlan.Step) (d : Dir) (m : Mode) (e : C.Expr) : List C.Stmt × C.Expr :=
  let t := a.ty
  match a.leg with
  | .keep => (if m.owns then [] else [incS e], e)
  | .slotBox => ([], cl (slotEntry t d m.top) [e])
  | .scalar | .image => match t with
    | .obj => (if m.owns then [] else [incS e], e)
    | .arr _ => ([], cl (entry t d m) [e])
    | .int | .struct .. | .adt _ | .sum _ => ([], cl (entry t d m.top) [e])
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => ([], cl (scalarOp d t) [e])

def image (d : Dir) (m : Mode) (t : Ty) (e : C.Expr) : List C.Stmt × C.Expr := child ((ImagePlan.Policy.native {}).step false t) d m e

def slotted (d : Dir) (m : Mode) (t : Ty) (e : C.Expr) : List C.Stmt × C.Expr := child ((ImagePlan.Policy.native {}).step true t) d m e

def rhs (slot : Bool) (d : Dir) (t : Ty) (x : C.Expr) : C.Rhs :=
  match d, t with
  | .box, .bool | .box, .u8 | .box, .u16 => .pure (.rd .box [x])
  | .unbox, .bool | .unbox, .u8 | .unbox, .u16 => .pure (.rd .unbox [x])
  | .unbox, .u64 => .pure (.rd (.unboxWord .u64) [x])
  | .unbox, .usize => .pure (.rd (.unboxWord .size) [x])
  | .box, .u64 => .call (.fx (.boxWord .u64)) [x]
  | .box, .usize => .call (.fx (.boxWord .size)) [x]
  | _, .struct .. | _, .arr _ | _, .adt _ | _, .sum _ | _, .int => crhs (entryIn slot t d .copy) [x]
  | _, .u32 | _, .f64 | _, .f32 | _, .obj | _, .u128 => crhs (scalarOp d t) [x]

inductive Shape where
  | arr (env : ArrOp.Env)
  | record (name : Ty.Key) (r : Rec) (order : List Nat)
  | sum (a : AdtInfo)
  | heap (a : AdtInfo)

end Conv

structure Conv where
  t : Ty
  shape : Conv.Shape
  identity : Bool
  scope : Bool
  consume : Bool
  linear : Bool
  shaped : Std.HashSet Ty.Key := {}

namespace Conv

def ofArr (env : ArrOp.Env) (scope consume : Bool) (shaped : Std.HashSet Ty.Key) : Conv :=
  { t := env.t, shape := .arr env, identity := !(env.place matches .fixed _), scope, consume,
    linear := env.place matches .contig | .planar | .strided _, shaped }

def of (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (shares : Ty.Shares) (t : Ty) (shaped : Std.HashSet Ty.Key := {}) : Option Conv :=
  let mk (shape : Shape) (identity : Bool) : Conv := { t, shape, identity, scope := shares.scope t, consume := t.movable, linear := false, shaped }
  match ArrOp.Env.of? lay t with
  | some env => some (ofArr env (shares.scope t) t.movable shaped)
  | none =>
    match t with
    | .adt n => adts[n]?.map fun a => mk (.heap a) true
    | .sum n => adts[n]?.map fun a => mk (.sum a) false
    | .struct name r =>
      if r.order == .hpl then (t.placedOn? lay adts).map fun (o, fs, _) => mk (.record name r (Gear.Layout.order o fs)) false
      else some (mk (.record name r (List.range r.fields.length)) false)
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .u128 => none

def shared (ty : C.Ty) (x : String) (copy : String) (o : C.Expr) : C.Stmt :=
  .when (.not (isEx o)) (.block [.decl ty x (cl copy [o]), cs "hpl_dec_ref" [o], .ret (vr x)])

def full (k : Nat) : C.Expr := nm (2 ^ (min k 7) - 1)

def cptrS (ce : C.Ty) (x : C.Expr) : C.Expr := .paren (.cast (.ptr ce) (cl "lean_sarray_cptr" [x]))

def read (env : ArrOp.Env) (x k : C.Expr) : C.Expr :=
  match env.place with
  | .contig => .index (cptrS (cTyC env.e) x) k
  | .planar => cl (env.sym .rd) [x, k]
  | .strided _ => cl (env.sym .ld) [x, k]
  | .ptr => cl "lean_array_get_core" [x, k]
  | .fixed _ => .index (.member x "e") k

def write (env : ArrOp.Env) (x k : C.Expr) (px : List C.Stmt × C.Expr) : C.Stmt :=
  seqS px.1 <| match env.place with
  | .contig => if env.masked then hs (env.sym .wr) [x, k, px.2, allE] else .set (.index (cptrS (cTyC env.e) x) k) px.2
  | .planar => hs (env.sym .wr) ([x, k, px.2] ++ (if env.masked then [allE] else []))
  | .strided _ => hs (env.sym .init) [x, k, px.2]
  | .ptr => .set (.index (cl "lean_array_cptr" [x]) k) px.2
  | .fixed _ => .set (.index (.member x "e") k) px.2

def arrFn (c : Conv) (env : ArrOp.Env) (d : Dir) (m : Mode) : C.Top :=
  let fixed := env.place matches .fixed _
  let nT : C.Ty := .named (tyName c.t)
  let link := if env.place matches .ptr then sta else sinl
  let n : C.Expr := match env.place with
    | .fixed k => nm k
    | .ptr | .contig | .planar | .strided _ => vr "n"
  let ix := if fixed then "i" else "k"
  let loop (body : C.Expr → List C.Stmt) : List C.Stmt := cvScope c.scope [forUp ix .size n (match body (vr ix) with | [s] => s | ss => .block ss)]
  let owned := m == .move
  let element := (ImagePlan.Policy.native c.shaped).step true env.e
  if (env.place matches .ptr) && element.leg == .keep then
    let x := if d == .box then "a" else "o"
    fnT link .obj (entry c.t d m) [(if m.owns then .obj else bo, x)] ((if m.owns then [] else [incS (vr x)]) ++ [.ret (vr x)])
  else
  match d with
  | .box =>
    let a := vr (if fixed then "v" else "a")
    let r := vr "r"
    let mine := owned && !fixed
    fnT link .obj (entry c.t .box m) [(if fixed then nT else if mine then .obj else bo, if fixed then "v" else "a")]
      ((if mine then [shared .obj "r" (entry c.t .box .copy) a] else []) ++
       (if fixed then [] else [.decl .size "n" (ArrOp.count env.place a)]) ++ [.decl .obj "r" (cl "lean_alloc_array" [n, n])] ++
       loop (fun k => [let p := child element .box m.inner (read env a k); seqS p.1 (.set (.index (cl "lean_array_cptr" [r]) k) p.2)]) ++
       (if c.linear then [ifLinear (if env.place matches .strided _ then "lean_array_is_marked_linear" else "lean_sarray_is_marked_linear") a r] else []) ++
       (if mine then [cs "lean_free_object" [a]] else []) ++ [.ret r])
  | .unbox =>
    let o := vr "o"
    let res := match env.place with
      | .fixed _ => "v"
      | .ptr => "r"
      | .contig | .planar | .strided _ => "a"
    let a := vr res
    let ret : C.Ty := if fixed then nT else .obj
    let size : List C.Stmt := match env.place with
      | .fixed k => [.when (cl "LEAN_UNLIKELY" [.bin .ne (pcall .arraySize [o]) (nm k)]) (cs "lean_internal_panic" [.str s!"hpl: a by-value array of {k} elements from an array of another length"])]
      | .ptr | .contig | .planar | .strided _ => [.decl .size "n" (pcall .arraySize [o])]
    let alloc : List C.Stmt := match env.place with
      | .contig | .planar => [.decl .obj "a" (cl "lean_alloc_sarray" [.sizeof (cTyC env.e).spell, n, n])]
      | .strided k => [.decl .obj "a" (cl "lean_alloc_array" [.tbin .mul (nm k) n, .tbin .mul (nm k) n]), .set (otherE a) (full k)]
      | .ptr => [.decl .obj "r" (cl "lean_alloc_array" [n, n])]
      | .fixed _ => []
    fnT link ret (entry c.t .unbox m) [(if owned then .obj else bo, "o")] (locals := if fixed then [(nT, "v")] else [])
      ((if owned then [shared ret (if fixed then "r" else res) (entry c.t .unbox .copy) o] else []) ++ size ++ alloc ++
       loop (fun k => [write env a k (child element .unbox m.inner (cl "lean_array_get_core" [o, k]))] ++
         (if element.release .unbox owned then [decS (cl "lean_array_get_core" [o, k])] else [])) ++
       (if c.linear then [ifLinear "lean_array_is_marked_linear" o a] else []) ++
       (if owned then [cs "lean_free_object" [o]] else []) ++ [.ret a])

def leanSet (f : ImagePlan.Member) (m : Mode) (o e : C.Expr) : List C.Stmt :=
  match f.lean with
  | .obj j => let px := child f.step .box m.inner e; px.1 ++ [.call none (.fx .ctorSet) [o, decE j, px.2]]
  | .usize j => [.call none (.fx .ctorSetUsize) [o, decE j, e]]
  | .scalar w off _ => [cs s!"lean_ctor_set_{scalarSuffix f.step.ty}" [o, offsetE w off, e]]

def leanGet (f : ImagePlan.Member) (m : Mode) (o dst : C.Expr) : List C.Stmt :=
  match f.lean with
  | .obj j => setX (child f.step .unbox m.inner (ctorGetE o j)) dst ++ (if f.step.release .unbox m.owns then [decS (ctorGetE o j)] else [])
  | .usize j => [.set dst (.rd .ctorGetUsize [o, decE j])]
  | .scalar w off _ => [.set dst (cl s!"lean_ctor_get_{scalarSuffix f.step.ty}" [o, offsetE w off])]

def recordTypedef (t : Ty) (r : Rec) (order : List Nat) : C.Top :=
  match t.cAbi? with
  | some a => .typedef (.named s!"struct {a.cname}") (tyName t)
  | none =>
    let ms := order.filterMap fun i => r.fields[i]?.map fun f => (cTyC f.2, s!"f{i}")
    .typedef (.agg (ms.map (·.1)) (ms.map (·.2))) (tyName t)

def sumTypedef (t : Ty) (a : AdtInfo) : C.Top :=
  let withF := (a.ctors.zip a.vals).filter (!·.2.isEmpty)
  let uTy : C.Ty := .uni (withF.map fun (_, fs) => .agg (fs.map cTyC) (fs.zipIdx.map fun (_, i) => s!"f{i}")) (withF.map fun (c, _) => s!"c{c.cidx}")
  .typedef (.agg [.u64, uTy] ["tag", "u"]) (tyName t)

def recordConv (c : Conv) (r : Rec) (slot : Bool) : List C.Top :=
  let t := c.t
  let ⟨size, usize, ssize⟩ := r.leanHdr
  let nT : C.Ty := .named (tyName t)
  let ix := (ImagePlan.Policy.native c.shaped).members slot r
  let o := vr "o"
  let fn (d : Dir) (m : Mode) : String := if slot then slotEntry t d m else entry t d m
  let mv (i : Nat) : C.Expr := .member (vr "v") (member t i)
  let alloc : C.Expr := cl "lean_alloc_ctor" [decE r.cidx, decE size, scalarSizeE usize ssize]
  let sets (m : Mode) : List C.Stmt := ix.flatMap fun f => leanSet f m o (mv f.native)
  let gets (m : Mode) : List C.Stmt := ix.flatMap fun f => leanGet f m o (mv f.native)
  [fnT sinl .obj (fn .box .copy) [(nT, "v")] ([.decl .obj "o" alloc] ++ cvScope c.scope (sets .copy) ++ [.ret o]),
   fnT sinl nT (fn .unbox .copy) [(bo, "o")] (locals := [(nT, "v")]) (cvScope c.scope (gets .copy) ++ [.ret (vr "v")])] ++
  (if !c.consume then [] else
    [fnT sinl nT (fn .unbox .move) [(.obj, "o")] (locals := [(nT, "v")])
       ((if size == 0 && usize == 0 && ssize == 0 then [.when (isSc o) (.ret (cl (fn .unbox .copy) [o]))] else []) ++
        [shared nT "r" (fn .unbox .copy) o] ++ cvScope c.scope (gets .move) ++ [cs "lean_free_object" [o], .ret (vr "v")]),
     fnT sinl .obj (fn .box .move) [(nT, "v")] ([.decl .obj "o" alloc] ++ cvScope c.scope (sets .move) ++ [.ret o])])

def recordFns (c : Conv) (name : Ty.Key) (r : Rec) (order : List Nat) : List C.Top :=
  [.comment s!"{name}", recordTypedef c.t r order] ++ recordConv c r false ++ recordConv c r true

def sumConv (cv : Conv) (a : AdtInfo) (slot : Bool) : List C.Top :=
  let t := cv.t
  let nT : C.Ty := .named (tyName t)
  let o := vr "o"
  let r := vr "r"
  let v := vr "v"
  let fn (d : Dir) (m : Mode) : String := if slot then slotEntry t d m else entry t d m
  let members := (ImagePlan.Policy.native cv.shaped).members slot
  let mem (c : Rec) (i : Nat) : C.Expr := .member (.member (.member v "u") s!"c{c.cidx}") s!"f{i}"
  let boxCase (m : Mode) (c : Rec) : Option Nat × C.Stmt :=
    if c.fields.isEmpty then (some c.cidx, .block [.assign "r" (bx (decE c.cidx)), .brk]) else
    (some c.cidx, .block ([.decl .obj "o" (cl "lean_alloc_ctor" [decE c.cidx, decE c.leanHdr.objs, scalarSizeE c.leanHdr.usize c.leanHdr.ssize])] ++
      (members c).flatMap (fun f => leanSet f m o (mem c f.native)) ++ [.assign "r" o, .brk]))
  let unboxCase (m : Mode) (c : Rec) : Option Nat × C.Stmt :=
    (some c.cidx, .block ([.set (.member v "tag") (decE c.cidx)] ++
      (members c).flatMap (fun f => leanGet f m o (mem c f.native)) ++ [.brk]))
  let sw (e : C.Expr) (arms : List (Option Nat × C.Stmt)) : C.Stmt := .switch e (arms ++ [(none, .call none (.fx .unreachable) [])])
  [fnT sinl .obj (fn .box .copy) [(nT, "v")] (locals := [(.obj, "r")]) (cvScope cv.scope [sw (.member v "tag") (a.ctors.map (boxCase .copy))] ++ [.ret r]),
   fnT sinl nT (fn .unbox .copy) [(bo, "o")] (locals := [(nT, "v")]) (cvScope cv.scope [sw (.rd .objTag [o]) (a.ctors.map (unboxCase .copy))] ++ [.ret v])] ++
  (if !cv.consume then [] else
    [fnT sinl nT (fn .unbox .move) [(.obj, "o")] (locals := [(nT, "v")])
       ([.when (isSc o) (.ret (cl (fn .unbox .copy) [o])), shared nT "r" (fn .unbox .copy) o] ++
        cvScope cv.scope [sw (.rd .objTag [o]) (a.ctors.map (unboxCase .move))] ++ [.when (.not (isSc o)) (cs "lean_free_object" [o]), .ret v]),
     fnT sinl .obj (fn .box .move) [(nT, "v")] (locals := [(.obj, "r")]) (cvScope cv.scope [sw (.member v "tag") (a.ctors.map (boxCase .move))] ++ [.ret r])])

def sumFns (c : Conv) (a : AdtInfo) : List C.Top :=
  [.comment s!"{a.name}, by value", sumTypedef c.t a] ++ sumConv c a false ++ sumConv c a true

def memberPath (t : Ty) (e : C.Expr) : List Nat → C.Expr
  | [] => e
  | i :: p => memberPath ((t.at? [i]).getD .obj) (.member e (member t i)) p

def gatherE (f : Rec.Field) (o : C.Expr) : C.Expr :=
  let m0 : Std.HashMap (List Nat) C.Expr := f.leaves.foldl (fun m l => m.insert l.path (getSlotE l.slot o)) {}
  let m := f.prefixes.reverse.foldl (fun m (p, pt) =>
    m.insert p (.cast (.named (tyName pt)) (.braces ((List.range pt.fieldCount).map fun i => .desig (member pt i) (m.getD (p ++ [i]) (nm 0)))))) m0
  m.getD [] (nm 0)

def scatterS (f : Rec.Field) (r e : C.Expr) : List C.Stmt :=
  f.leaves.map fun l => setSlotS l.slot r (memberPath f.ty e l.path)

def heapFns (c : Conv) (a : AdtInfo) (d : Dir) (m : Mode) : List C.Top :=
  let t := c.t
  let shaped := c.shaped
  let fn := entry t d m
  let arg : C.Ty := if m.owns then .obj else bo
  if shaped.contains a.name then
    let o := vr "o"
    [fnT sta .obj s!"{fn}_i" [(arg, "o")] ((if m.owns then [] else [incS o]) ++ [.ret o]),
     fnT sta .obj fn [(arg, "o")] [.ret (cl s!"{fn}_i" [o])]]
  else
  let toLean := d == .box
  let owns := m.owns
  let tag := keyE t
  let o := vr "o"
  let r := vr "r"
  let hole := vr "hole"
  let res := vr "res"
  let free : List C.Stmt := if owns then [cs "lean_free_object" [o]] else []
  let cases := a.ctors.map fun c =>
    let (hdr, fields) := (ImagePlan.Policy.native shaped).cells c
    let self := (fields.filter fun f => f.step.ty == t && f.step.leg == .image).getLast?
    let h := if toLean then c.leanHdr else hdr
    let sets := (fields.filter fun a => self.all (·.native != a.native)).zipIdx.flatMap fun (a, k) =>
      let f := a.native
      let (src, dst) := a.slots d
      let split := !f.leaves.isEmpty
      let x := if toLean && split then gatherE f o else getSlotE src o
      let put (e : C.Expr) : List C.Stmt := if !toLean && split then scatterS f r e else [setSlotS dst r e]
      if !(f.lean matches .obj _) then put x
      else
        let (pre, e) := child a.step d m.inner x
        if f.ty == .obj then pre ++ put e
        else pre ++ [.decl (if dst matches .obj _ then .obj else cTyC f.ty) s!"_v{k}" e] ++ put (.var s!"_v{k}") ++
          (if a.step.release d owns then [decS x] else [])
    let tail : List C.Stmt := match self with
      | some f =>
        let (src, dst) := f.slots d
        match src, dst with
        | .obj si, .obj di => [.assign "hole" (.addr (.index (.arrow (cl "lean_to_ctor" [r]) "m_objs") (decE di)))] ++
            (if owns then [.decl .obj "n" (ctorGetE o si)] ++ free ++ [.assign "o" (vr "n")] else [.assign "o" (ctorGetE o si)]) ++ [.brk]
        | _, _ => free ++ [.ret res]
      | none => free ++ [.ret res]
    ((some c.cidx : Option Nat), C.Stmt.block ([.decl .obj "r" (cl "lean_alloc_ctor" [decE c.cidx, decE h.objs, scalarSizeE h.usize h.ssize])] ++
      (if owns then [] else [cvPut o tag r]) ++ sets ++ [.set (.deref hole) r] ++ tail))
  [fnT sta .obj s!"{fn}_i" [(arg, "o")] (locals := [(.obj, "res")])
     [.decl (.ptr .obj) "hole" (.addr res),
      .loop false ([
        .when (isSc o) (.block [.set (.deref hole) o, .ret res]),
        .block [.decl .obj "c" (cl "hpl_cv_get" [o, tag]), .when (vr "c") (.block ([incS (vr "c"), .set (.deref hole) (vr "c")] ++ (if owns then [cs "hpl_dec_ref" [o]] else []) ++ [.ret res]))]] ++
        (if owns then [.when (.not (isEx o)) (.block [.set (.deref hole) (cl s!"{entry t d .copy}_i" [o]), cs "hpl_dec_ref" [o], .ret res])] else []) ++
        [.switch (.rd .ptrTag [o]) (cases ++ [(none, .call none (.fx .unreachable) [])])])],
   fnT sta .obj fn [(arg, "o")] (cvScope c.scope [.decl .obj "r" (cl s!"{fn}_i" [o])] ++ [.ret r])]

def identityFns (c : Conv) : List C.Top :=
  if !c.identity || c.shape matches .heap _ then [] else
  let o := vr "o"
  let r := vr "r"
  ([ImagePlan.Dir.box, .unbox].map fun d =>
    fnT sinl .obj (entry c.t d .nested) [(bo, "o")] [cvHit o (keyE c.t), .decl .obj "r" (cl (entry c.t d .copy) [o]), cvPut o (keyE c.t) r, .ret r]) ++
  (if !c.consume then [] else [ImagePlan.Dir.box, .unbox].map fun d =>
    fnT sinl .obj (entry c.t d .nestedMove) [(.obj, "o")]
      [.block [.decl .obj "c" (cl "hpl_cv_get" [o, keyE c.t]), .when (vr "c") (.block [incS (vr "c"), cs "hpl_dec_ref" [o], .ret (vr "c")])],
       .when (.not (isEx o)) (.block [.decl .obj "r" (cl (entry c.t d .nested) [o]), cs "hpl_dec_ref" [o], .ret r]),
       .ret (cl (entry c.t d .move) [o])])

def fns (c : Conv) : List C.Top :=
  match c.shape with
  | .arr env => [arrFn c env .box .copy, arrFn c env .unbox .copy] ++ (if c.consume then [arrFn c env .box .move, arrFn c env .unbox .move] else [])
  | .record name r order => recordFns c name r order
  | .sum a => sumFns c a
  | .heap a => [.comment s!"{a.name}, hpl's layout"] ++ heapFns c a .box .copy ++ heapFns c a .unbox .copy ++
      (if c.consume then heapFns c a .box .move ++ heapFns c a .unbox .move else [])

def protos (c : Conv) : List C.Top :=
  let ps (fs : List C.Top) : List C.Top := fs.filterMap fun
    | .item (.fn f) _ => some (.item (.proto f.link f.ret f.sym (f.params.map fun (t, _) => (t, ""))))
    | _ => none
  match c.shape with
  | .arr env => if c.identity then ps ([arrFn c env .box .copy, arrFn c env .unbox .copy] ++ (if c.consume then [arrFn c env .box .move, arrFn c env .unbox .move] else []) ++ identityFns c) else []
  | .heap a => ps ((heapFns c a .box .copy).drop 1 ++ (heapFns c a .unbox .copy).drop 1 ++
      (if c.consume then (heapFns c a .box .move).drop 1 ++ (heapFns c a .unbox .move).drop 1 else []))
  | .record .. | .sum _ => []

end Conv

end Hpl.EmitC
