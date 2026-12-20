module

public import Hpl.Spec.C
public import Hpl.Back.C
public import Lean.Environment
public import Hpl.Front.IRKey
import HplRt.Layout
import Hpl.Front.CSym
import Hpl.Front.PrimSym
import Hpl.Front.LeanWf
import Hpl.Front.Fresh
import Gear.Bits
import Lean.Compiler.NameMangling
import Std.Data.HashMap.AdditionalOperations
open Gear

public section

open Lean

namespace Hpl

def Baked.Obj.bytes : Baked.Obj → Nat
  | .ctor _ fs data => 8 + 8 * fs.size + data.size
  | .thunk _ => 24
  | .str s => 32 + s.utf8ByteSize + 1
  | .arr xs => 24 + 8 * xs.size
  | .sarr _ _ data => 24 + data.size
  | .big k => 24 + 8 * (if k == 0 then 0 else 1 + k.natAbs.log2 / 64)
  | .clo _ _ _ fs => 24 + 8 * fs.size

end Hpl

namespace Hpl.EmitC
open CSym (symbol)

def cTyC0 : Ty → C.Ty
  | .bool | .u8 => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64
  | .usize => .size
  | .u128 => .named "hpl_u128"
  | .f64 => .f64
  | .f32 => .f32
  | .obj | .int | .arr _ | .adt _ => .obj
  | .struct .. => .void
  | .sum _ => .void

def cTy (t : Ty) : String := (cTyC0 t).spell

private def underLocal (env : Environment) (locals : NameSet) : Name → Bool
  | .anonymous => false
  | n@(.str p _) | n@(.num p _) =>
    if locals.contains n || env.contains n then (env.getModuleIdxFor? n).isNone else underLocal env locals p

def symbolIn (env : Environment) (locals defined : NameSet) (n : Name) : Except String String :=
  if defined.contains n && !locals.contains n && !env.contains n && !underLocal env locals n then
    (symbol env n).map (· ++ "___hpl_in_" ++ env.mainModule.mangle "")
  else symbol env n

def Gen.v (x : Var) : String := s!"x_{x}"
open Gen

def cfn (f : String) : C.Callee := .c (.var f)

def cst (f : String) (as : List C.Expr) : C.Stmt := .call none (cfn f) as

inductive ProfileOp
  | hit | call | alloc | copy | setIn | start | stop | fn | trace | wrapped

def ProfileOp.spell : ProfileOp → String
  | .hit => "hpl_prof_hit" | .call => "hpl_prof_call" | .alloc => "hpl_prof_alloc" | .copy => "hpl_prof_copy"
  | .setIn => "hpl_prof_setin" | .start => "hpl_prof_start" | .stop => "hpl_prof_stop"
  | .fn => "hpl_prof_fn" | .trace => "hpl_prof_trace" | .wrapped => "hpl_prof_wrapped"

def ProfileOp.stmt (op : ProfileOp) (as : List C.Expr) : C.Stmt := cst op.spell as

def crhs (f : String) (as : List C.Expr) : C.Rhs := .call (cfn f) as

def addTerms : C.Expr → List C.Expr
  | .bin .add a b => addTerms a ++ [b]
  | e => [e]

def plus : List C.Expr → C.Expr
  | [] => .lit (.dec 0)
  | e :: es => es.foldl (.bin .add) e

def litN (n : Nat) : C.Expr := .lit (.dec n)

def hdrE (tag other size : C.Expr) : C.Expr :=
  .braces [.desig "m_rc" (litN 0), .desig "m_cs_sz" size, .desig "m_other" other, .desig "m_tag" tag]

def hdrN (tag other size : Nat) : C.Expr := hdrE (litN tag) (litN other) (litN (if size < 65536 then size else 0))

def tagN (t : UInt8) : Nat := t.toNat

def objSizeE (base : String) (words : Nat) : C.Expr := .bin .add (.sizeof base) (.tbin .mul (.sizeof "void*") (litN words))

def sglobal (t : C.Ty) (x : String) (init : C.Expr) : C.Item := .global { scope := .static } (.const t) x (some init)

def addrObj (x : String) : C.Expr := .cast .obj (.addr (.var x))

def mpzTy (k : Nat) : C.Ty := .agg [.named "lean_object", .int, .int, .ptr (.const .u64), .arrN .u64 k] ["h", "alloc", "size", "d", "l"]

def mpzE (glob : String) (v : Int) : C.Ty × C.Expr :=
  let ls := CText.limbs64 v.natAbs
  (mpzTy ls.length, .braces [hdrN (tagN HplRt.Layout.Tag.mpz) 0 (Baked.Obj.big v).bytes, litN 0, if v < 0 then .neg (litN ls.length) else litN ls.length,
    .member (.var glob) "l", .braces (ls.map fun l => .lit (.u64 l))])

def strE (s : String) : C.Expr :=
  .braces [.desig "m_header" (hdrN (tagN HplRt.Layout.Tag.string) 0 0), .desig "m_size" (litN (s.utf8ByteSize + 1)), .desig "m_capacity" (litN (s.utf8ByteSize + 1)),
    .desig "m_length" (litN s.length), .desig "m_data" (.str s)]

def bytesE (bs : ByteArray) : C.Expr := .braces (bs.toList.map fun b => litN b.toNat)

def natLit (n : Nat) (glob : String) : List C.Item × C.Rhs :=
  if n < 2^32 then ([], .pure (.rd .unsignedToNat [.lit (.decU n)]))
  else if n < 2^63 then ([], .ite (.bin .le (.lit (.u64 n)) (.var "LEAN_MAX_SMALL_NAT")) ([], .pure (.rd .box [.lit (.u64 n)])) ([], crhs "lean_cstr_to_nat" [.str (toString n)]))
  else
    let (t, init) := mpzE glob n
    ([sglobal t glob init], .ite (.bin .eq (.sizeof "void*") (litN 8)) ([], .pure (addrObj glob)) ([], crhs "lean_cstr_to_nat" [.str (toString n)]))

def descInit (flat lean : String) : C.Expr :=
  .braces [hdrE (litN 0) (litN 0) (.sizeof "hpl_cdesc"), .cast (.ptr .void) (.var flat), .cast (.ptr .void) (.var lean)]

def scalarObjE (n : Nat) : C.Expr :=
  .cast .obj (.paren (.bin .bor (.paren (.bin .shl (.cast .size (.lit (.decU n))) (litN 1))) (litN 1)))

def closureE (fn : String) (arity : Nat) (objs : List C.Expr) : C.Expr :=
  .braces [.desig "m_header" (hdrE (litN (tagN HplRt.Layout.Tag.closure)) (litN 0) (objSizeE "lean_closure_object" objs.length)), .desig "m_fun" (.cast (.ptr .void) (.var fn)),
    .desig "m_arity" (litN arity), .desig "m_num_fixed" (litN objs.length), .desig "m_objs" (.braces objs)]

def staticVal (p : String) (fl : Name → Nat → Nat → Option (String × String) := fun _ _ _ => none) : SVal → StateM (Nat × Std.HashMap SVal C.Expr) (List C.Item × C.Expr)
  | .scalar n => return ([], scalarObjE n)
  | s => do
    if let some e := (← get).2[s]? then return ([], e)
    let (defs, e) ← match s with
      | .scalar n => pure ([], scalarObjE n)
      | .str v => do
        let i ← modifyGet fun (i, m) => (i, (i + 1, m))
        pure ([sglobal (.named "lean_string_object") s!"{p}{i}" (strE v)], addrObj s!"{p}{i}")
      | .clo g sym arity fs => do
        let rs ← fs.attach.mapM fun ⟨f, _⟩ => staticVal p fl f
        let i ← modifyGet fun (i, m) => (i, (i + 1, m))
        match fl g fs.length arity with
        | some (tramp, fsym) =>
          pure (rs.flatMap (·.1) ++ [sglobal (.named "hpl_cdesc") s!"{p}{i}d" (descInit fsym sym),
              sglobal (.named "lean_closure_object") s!"{p}{i}" (closureE tramp (arity + 1) (addrObj s!"{p}{i}d" :: rs.map (·.2)))],
            addrObj s!"{p}{i}")
        | none =>
          pure (rs.flatMap (·.1) ++ [sglobal (.named "lean_closure_object") s!"{p}{i}" (closureE sym arity (rs.map (·.2)))], addrObj s!"{p}{i}")
      | .ctor cidx fs => do
        let rs ← fs.attach.mapM fun ⟨f, _⟩ => staticVal p fl f
        let i ← modifyGet fun (i, m) => (i, (i + 1, m))
        pure (rs.flatMap (·.1) ++ [sglobal (.agg [.named "lean_object", .arrN .obj fs.length] ["h", "f"]) s!"{p}{i}"
            (.braces [hdrE (litN cidx) (litN fs.length) (objSizeE "lean_ctor_object" fs.length), .braces (rs.map (·.2))])],
          addrObj s!"{p}{i}")
    modify fun (i, m) => (i, m.insert s e)
    return (defs, e)

def boxLitE (n : Nat) : C.Expr := .rd .box [if n < 2 ^ 31 then litN n else .lit (.u64 n)]

def bakedRefE (pfx : String) : Baked.Ref → C.Expr
  | .box n => .paren (.cast .obj (.cast .size (.lit (.u64 (2 * n + 1)))))
  | .obj i => .paren (addrObj s!"{pfx}{i}")

def bakedAssert : C.Item :=
  .staticAssert (.bin .land (.bin .eq (.sizeof "void*") (litN 8)) (.bin .eq (.var "__BYTE_ORDER__") (.var "__ORDER_LITTLE_ENDIAN__")))
    "hpl: baked constants assume a 64-bit little-endian target"

def closureAssert : C.Item :=
  .staticAssert (.bin .eq (.var "LEAN_CLOSURE_MAX_ARGS") (litN maxClosureArgs))
    s!"hpl: the flat-call tables and pap prototypes assume LEAN_CLOSURE_MAX_ARGS == {maxClosureArgs}"

private def objHead : C.Ty × String := (.named "lean_object", "h")

private def aggOf (fs : List (C.Ty × String)) : C.Ty := .agg (fs.map (·.1)) (fs.map (·.2))

private def arrFields (n : Nat) (d : C.Ty) : List (C.Ty × String) :=
  [objHead, (.size, "sz"), (.size, "cap")] ++ (if n == 0 then [] else [(.arrN d n, "d")])

def bakedItems {m : Type → Type} [Monad m] (pfx : String) (objs : Array Baked.Obj) (entry : Name → m String) : m (List C.Item) := do
  let r := bakedRefE pfx
  let refs (fs : Array Baked.Ref) : List C.Expr := if fs.isEmpty then [] else [.braces (fs.toList.map r)]
  let mut out : Array C.Item := #[]
  let mut protos : Std.HashSet String := {}
  for h : i in [0:objs.size] do
    let x := s!"{pfx}{i}"
    let o := objs[i]
    match o with
    | .ctor tag fs data =>
      let tys := [objHead] ++ (if fs.isEmpty then [] else [(.arrN .obj fs.size, "f")]) ++ (if data.isEmpty then [] else [(.arrN .u8 data.size, "s")])
      out := out.push (sglobal (aggOf tys) x (.braces ([hdrN tag fs.size o.bytes] ++ refs fs ++ (if data.isEmpty then [] else [bytesE data]))))
    | .thunk v =>
      out := out.push (sglobal (aggOf [objHead, (.obj, "v"), (.obj, "c")]) x (.braces [hdrN (tagN HplRt.Layout.Tag.thunk) 0 o.bytes, r v, .var "NULL"]))
    | .str s => out := out.push (sglobal (.named "lean_string_object") x (strE s))
    | .arr xs =>
      out := out.push (sglobal (aggOf (arrFields xs.size .obj)) x (.braces ([hdrN (tagN HplRt.Layout.Tag.array) 0 0, litN xs.size, litN xs.size] ++ refs xs)))
    | .sarr es n data =>
      out := out.push (sglobal (aggOf (arrFields data.size .u8)) x
        (.braces ([hdrN (tagN HplRt.Layout.Tag.sarray) es 0, litN n, litN n] ++ (if data.isEmpty then [] else [bytesE data]))))
    | .big k =>
      let (t, e) := mpzE x k
      out := out.push (sglobal t x e)
    | .clo f exported arity fs =>
      let sym ← match exported with
        | some s => pure s
        | none => entry f
      if exported.isSome && !protos.contains sym then
        out := out.push (.proto { scope := .plain } .obj sym (if arity > maxClosureArgs then [(.ptr .obj, "")] else List.replicate arity (.obj, "")))
        protos := protos.insert sym
      out := out.push (sglobal (aggOf ([objHead, (.ptr .void, "fun"), (.u16, "arity"), (.u16, "fixed")] ++ (if fs.isEmpty then [] else [(.arrN .obj fs.size, "f")]))) x
        (.braces ([hdrN (tagN HplRt.Layout.Tag.closure) 0 o.bytes, .cast (.ptr .void) (.var sym), litN arity, litN fs.size] ++ refs fs)))
  return out.toList

def boxOp : Ty → String
  | .usize => "lean_box_usize" | .u32 => "lean_box_uint32" | .u64 => "lean_box_uint64"
  | .f64 => "lean_box_float" | .f32 => "lean_box_float32" | .bool | .u8 | .u16 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => "lean_box"

def ffiHelperName (exts : List ExtFn) (e : ExtFn) : String :=
  match e.kind with
  | .cffi sym glue .. =>
    let first := exts.find? fun x => match x.kind with | .cffi s .. => s == sym | _ => false
    if first.all (·.name == e.name) then s!"hpl_ffi_{sym}" else s!"hpl_ffi_{sym}_{glue}"
  | _ => ""

def unboxOp : Ty → String
  | .usize => "lean_unbox_usize" | .u32 => "lean_unbox_uint32" | .u64 => "lean_unbox_uint64"
  | .f64 => "lean_unbox_float" | .f32 => "lean_unbox_float32" | .bool | .u8 | .u16 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => "lean_unbox"

def scalarSuffix : Ty → String
  | .f64 => "float" | .f32 => "float32" | .u16 => "uint16" | .u32 => "uint32" | .u64 => "uint64" | .usize => "usize"
  | .bool | .u8 | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => "uint8"

inductive PureFn where
  | isExclusive | arraySize | arrayCapacity | sarraySize | sarrayCapacity | sarrayElemSize | byteSize
  | closureFun | closureNumFixed | closureGet | ptrOther | smallElems | tag1 | hasComp
  | expect | unpred | likely | memcmp | offsetof | f64OfBits | f32OfBits | u32Const | u128 (op : String) | s2v | v2s | lbfOut
  | ctorObjCptr | ctorGetScalar (t : Ty)

def PureFn.spell : PureFn → String
  | .isExclusive => "lean_is_exclusive" | .arraySize => "lean_array_size" | .arrayCapacity => "lean_array_capacity"
  | .sarraySize => "lean_sarray_size" | .sarrayCapacity => "lean_sarray_capacity" | .sarrayElemSize => "lean_sarray_elem_size"
  | .byteSize => "lean_object_byte_size" | .closureFun => "lean_closure_fun" | .closureNumFixed => "lean_closure_num_fixed"
  | .closureGet => "lean_closure_get" | .ptrOther => "lean_ptr_other" | .smallElems => "hpl_small_elems" | .tag1 => "hpl_tag1"
  | .hasComp => "hpl_has_comp" | .expect => "__builtin_expect" | .unpred => C.FnMacro.unpred.spell | .likely => "LEAN_LIKELY" | .memcmp => "__builtin_memcmp" | .offsetof => "__builtin_offsetof"
  | .f64OfBits => "hpl_f64_of_bits" | .f32OfBits => "hpl_f32_of_bits" | .u32Const => "UINT32_C" | .u128 op => s!"hpl_u128_{op}"
  | .s2v => C.FnMacro.s2v.spell | .v2s => C.FnMacro.v2s.spell | .lbfOut => "hpl_lbf_out" | .ctorObjCptr => "lean_ctor_obj_cptr"
  | .ctorGetScalar t => s!"lean_ctor_get_{scalarSuffix t}"

def pcall (f : PureFn) (as : List C.Expr) : C.Expr := .call (.var f.spell) as

def Gen.offset (words off : Nat) : String :=
  if words == 0 then s!"{off}" else if off == 0 then s!"sizeof(void*)*{words}" else s!"sizeof(void*)*{words} + {off}"

def scalarSize (usize ssize : Nat) : String :=
  if usize == 0 then s!"{ssize}" else if ssize == 0 then s!"sizeof(size_t)*{usize}"
  else s!"sizeof(size_t)*{usize} + {ssize}"

def natFastFns : List (String × String) := [("lean_nat_log2", "hpl_n_log2"), ("lean_nat_pow", "hpl_n_pow"), ("lean_nat_gcd", "hpl_n_gcd")]

def flatSigOfDecl (d : Decl) : List Ty × Ty := (d.params.drop 1 |>.map (·.2.lay), d.ret.lay)

def trampSym (key : String) (k : Nat) : String := s!"hpl_ft_{key}_{k}"

def tableSym (key : String) : String := s!"hpl_ft_{key}"

def flatIo (d : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (inout split : Bool) (ps : List Ty) (r : Ty) : Option Nat :=
  if !inout || split then none else ps.findIdx? fun t => t == r && t matches .struct .. && (t.layoutOn? d adts).any (·.1 > 16)

def fkey (d : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (inout split : Bool) (ps : List Ty) (r : Ty) : String :=
  flatKey ps r ++ (if (flatIo d adts inout split ps r).isSome then "_I" else "")

def flatItems (key : String) (ps : List Ty) : List C.Item :=
  let m := ps.length
  let ks := List.range (maxClosureArgs - min maxClosureArgs (m + 1) + 1)
  let weak : C.Link := { scope := .plain, attrs := [.weak] }
  let tramps := ks.filterMap fun k =>
    let n := k + m
    if n == 0 then none else
    let as := (List.range n).map (s!"a{·}")
    let fnp : C.Ty := .fnPtr .obj (List.replicate n .obj)
    let params : List (C.Ty × String) := (.obj, "d") :: as.map fun a => (.obj, a)
    let body : List C.Stmt := [.ret (.call (.paren (.cast fnp (.arrow (.paren (.cast (.ptr (.named "hpl_cdesc")) (.var "d"))) "lean"))) (as.map .var))]
    some (.fn { link := weak, ret := .obj, sym := trampSym key k, params, locals := [], body })
  let cells := (List.range maxClosureArgs).map fun i => if i ≥ 1 && i - 1 ∈ ks && i - 1 + m > 0 then C.Expr.cast (.ptr .void) (.var (trampSym key (i - 1))) else litN 0
  tramps ++ [.global weak (.arrN (.const (.ptr .void)) .closureMaxArgs) (tableSym key) (some (.braces cells))]

def argsEntry (d : Decl) : Bool :=
  d.internal && d.params.length > maxClosureArgs && (match d.made with | (_, .clo _) :: _ => true | _ => false)

def cloCall (d : Decl) : Bool :=
  d.voids.isEmpty && d.borrowed.isEmpty && d.params.length ≤ maxClosureArgs && cTyC0 d.ret.lay == .obj && d.params.all (cTyC0 ·.2.lay == .obj)

def boxable (d : Decl) : Bool :=
  (d.ret.lay.isScalar || cTyC0 d.ret.lay == .obj) && d.params.all fun (_, t) => t.lay.isScalar || cTyC0 t.lay == .obj

inductive PapEntry where
  | own | args | boxed | lean | unavailable
  deriving BEq

def papEntry (d : Decl) : PapEntry :=
  if !d.internal then .lean
  else if argsEntry d then .args
  else if cloCall d then .own
  else if boxable d then .boxed
  else if (d.madeAs .lib).isSome then .lean
  else .unavailable

def staticHeld (g : Name) (n : Nat) : SVal → List Nat
  | .clo f _ a fs => (if f == g && a == n then [fs.length] else []) ++ fs.flatMap (staticHeld g n)
  | .ctor _ fs => fs.flatMap (staticHeld g n)
  | .scalar _ | .str _ => []

def tyKey (t : Ty) : UInt64 := Ty.hashOf t

def tyName (t : Ty) : String :=
  match t with
  | .struct .. => s!"hpl_s{tyKey t}"
  | .adt _ => s!"hpl_t{tyKey t}"
  | .sum _ => s!"hpl_v{tyKey t}"
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .u128 => s!"hpl_a{tyKey t}"

def checkKeys (tab : Array Ty) : Except String Unit := do
  let mut seen : Std.HashMap UInt64 Ty := {}
  for t in tab do
    let (prev, next) := seen.getThenInsertIfNew? (tyKey t) t
    if let some u := prev then
      if u == t && !u.sameStorage t then
        throw s!"leaner: conflicting storage for `{t.show}` would use the same C conversion helpers (`{tyName t}`)"
      throw s!"leaner: internal error: `{u.show}` and `{t.show}` hash to the same C type key (EmitC.tyKey)"
    seen := next

def cTyC : Ty → C.Ty
  | .struct .lb .. => .named "hpl_lb"
  | t@(.struct ..) | t@(.sum _) => .named (tyName t)
  | t => cTyC0 t

def cTyIn (t : Ty) : String := (cTyC t).spell

def scalarTyC : Ty → Option C.Ty
  | .bool | .u8 => some .u8 | .u16 => some .u16 | .u32 => some .u32 | .u64 => some .u64 | .usize => some .size
  | _ => catchall% none

def decE (n : Nat) : C.Expr := if n < 2 ^ 31 then .lit (.dec n) else .raw (toString n)

def offsetE (words off : Nat) : C.Expr :=
  if words == 0 then decE off else if off == 0 then .tbin .mul (.sizeof "void*") (decE words)
  else .bin .add (.tbin .mul (.sizeof "void*") (decE words)) (decE off)

def plusOffsetE (b : C.Expr) (words off : Nat) : C.Expr :=
  match offsetE words off with
  | .bin .add m o => .bin .add (.bin .add b m) o
  | e => .bin .add b e

def scalarSizeE (usize ssize : Nat) : C.Expr :=
  if usize == 0 then decE ssize else if ssize == 0 then .tbin .mul (.sizeof "size_t") (decE usize)
  else .bin .add (.tbin .mul (.sizeof "size_t") (decE usize)) (decE ssize)

def litE (glob : String) : Lit → List C.Item × C.Rhs
  | .nat n => natLit n glob
  | .str s => ([sglobal (.named "lean_string_object") glob (strE s)], .pure (addrObj glob))
  | .bool b => ([], .pure (.lit (.dec (if b then 1 else 0))))
  | .int .u64 n => ([], .pure (.lit (.u64 n)))
  | .int .usize n => ([], .pure (.paren (.cast .size (.lit (.u64 n)))))
  | .int .bool n | .int .u8 n => ([], .pure (.paren (.cast .u8 (.lit (.decU n)))))
  | .int .u16 n => ([], .pure (.paren (.cast .u16 (.lit (.decU n)))))
  | .int .u32 n => ([], .pure (.paren (.cast .u32 (.lit (.decU n)))))
  | .erased => ([], .pure (.rd .box [.lit (.dec 0)]))
  | .int t@(.f64) n | .int t@(.f32) n | .int t@(.obj) n | .int t@(.int) n | .int t@(.struct ..) n | .int t@(.arr _) n | .int t@(.adt _) n | .int t@(.sum _) n | .int t@(.u128) n =>
    ([], .pure (.raw s!"(({cTy t}){n}u)"))
  | .f64 bits => ([], .pure (pcall .f64OfBits [.lit (.u64 bits.toNat)]))
  | .f32 bits => ([], .pure (pcall .f32OfBits [pcall .u32Const [.lit (.dec bits.toNat)]]))
  | .boxed .. | .static .. => ([], .pure (.rd .box [.lit (.dec 0)]))

def vE (x : Var) : C.Expr := .var (v x)

def spineMasksE (rec : List (Nat × List Nat)) : List C.Expr :=
  let n := rec.foldl (fun n (c, _) => max n (c + 1)) 0
  let ms := (List.range n).map fun c => Bits.maskOf ((rec.lookup c).getD [])
  [.cast (.arr (.const .u64)) (.braces (ms.map fun m => .raw s!"{m}ULL")), decE n]

def libmFns : List String := leanLibmSyms

def hplOverrides : List (String × String) :=
  ["lean_dec_ref_cold", "lean_dec_ref", "lean_dec", "lean_ensure_exclusive_array", "lean_array_uset", "lean_array_fset", "lean_array_set",
   "lean_array_pop", "lean_array_uswap", "lean_array_fswap", "lean_array_swap", "lean_array_get_size"].map fun l => (l, "hpl_" ++ (l.drop 5).toString)

def overrideSym (fn : String) : String := (hplOverrides.lookup fn).getD fn

def callName (fn : String) : String := if libmFns.contains fn then "hpl_libm_" ++ fn else ((natFastFns.lookup fn).getD fn)

def Gen.args (xs : List Var) : String := ", ".intercalate (xs.map v)

def cKeywords : List String := ["auto","break","case","char","const","continue","default","do","double","else","enum","extern","float","for","goto","if","inline","int","long","register","restrict","return","short","signed","sizeof","static","struct","switch","typedef","union","unsigned","void","volatile","while","bool","true","false","NULL","main"]

def plainC (s : String) : Bool :=
  CText.isIdent s && !cKeywords.contains s
    && !s.startsWith "lean_" && !s.startsWith "hpl_"

end Hpl.EmitC
