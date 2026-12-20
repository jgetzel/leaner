module

public import Hpl.Front.Prim
public import Hpl.Front.IR.Expr
public import Hpl.Front.Import.RtEntry
public import Gear.Bits
public import Hpl.Front.IR.ClosureAbi

public section

namespace Hpl.Unique

inductive Own where
  | target | borrow | owned | retain | erased
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Res where
  | shared | elem | oob | excl | iff | fresh
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Alloc where
  | none | grow | alloc | copy
  deriving BEq, DecidableEq, Repr, Inhabited

structure Entry where
  roles : List Own
  res : Res
  alloc : Alloc := .none
  deriving BEq, Repr, Inhabited

end Hpl.Unique

namespace Hpl

open Lean
open Unique (Own Res Alloc)

def AOp.uniq (c : Cont) : AOp → Option Unique.Entry
  | .size | .usize => some ⟨[.borrow], .shared, .none⟩
  | .get! | .getBor! => some ⟨(if c == .arr then [.retain] else []) ++ [.borrow, .borrow], if c == .arr then .elem else .shared, .none⟩
  | .get | .uget | .getBor | .ugetBor => some ⟨[.borrow, .borrow], if c == .arr then .elem else .shared, .none⟩
  | .set! => some ⟨[.target, .borrow, if c == .arr then .owned else .borrow], .oob, .none⟩
  | .set | .uset => some ⟨[.target, .borrow, if c == .arr then .owned else .borrow], .excl, .none⟩
  | .push => some ⟨[.target, if c == .arr then .owned else .borrow], .iff, .grow⟩
  | .pop => some ⟨[.target], .excl, .none⟩
  | .swap => some ⟨[.target, .borrow, .borrow], .excl, .none⟩
  | .swapIfInBounds => some ⟨[.target, .borrow, .borrow], .oob, .none⟩
  | .replicate => some ⟨[.owned, .owned], .fresh, .alloc⟩
  | .mkEmpty => some ⟨[.borrow], .fresh, .alloc⟩
  | .append | .reverse | .shrink | .extract | .small _ => none

def StrOp.uniq : StrOp → Option Unique.Entry
  | .byteSize | .length => some ⟨[.borrow], .shared, .none⟩
  | .push | .append => some ⟨[.target, .borrow], .iff, .grow⟩
  | .getByte | .get | .getFast | .next | .nextFast | .atEnd | .extract => none

def PrimOp.uniq : PrimOp → Option Unique.Entry
  | .arr c o => AOp.uniq c o
  | .str o => StrOp.uniq o
  | .markLinear .arr => some ⟨[.target], .excl, .none⟩
  | .markLinear .sarr | .markLinear .str | .propagateMark _ | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .ref _ => none

structure CTwins where
  unchecked : Bool := false
  selems : Bool := false
  uncheckedS : Bool := false
  nocap : Bool := false

def AOp.twins (c : Cont) : AOp → CTwins
  | .set! | .set | .uset => { unchecked := true, selems := c == .arr, uncheckedS := c == .arr }
  | .push => { unchecked := true, nocap := true }
  | .pop => { unchecked := c == .arr, selems := c == .arr, uncheckedS := c == .arr }
  | .swap | .swapIfInBounds => { unchecked := c == .arr, selems := c == .arr }
  | .get! | .get | .uget => { selems := c == .arr }
  | .size | .usize | .replicate | .mkEmpty | .append | .reverse | .shrink | .extract | .ugetBor | .getBor | .getBor! | .small _ => {}

def AOp.borrow : AOp → AOp
  | .get! => .getBor! | .get => .getBor | .uget => .ugetBor
  | o => o

def _root_.Hpl.Num.sym : Num → String
  | .nat => "nat" | .u8 => "uint8" | .u16 => "uint16" | .u32 => "uint32" | .u64 => "uint64" | .usize => "usize"
  | .i8 => "int8" | .i16 => "int16" | .i32 => "int32" | .i64 => "int64" | .isize => "isize" | .f32 => "float32"

def _root_.Hpl.IntOp.word : IntOp → String × List Bool × Bool
  | .add => ("hpl_i_add", [true, true], true) | .sub => ("hpl_i_sub", [true, true], true)
  | .mul => ("hpl_i_mul", [true, true], true) | .neg => ("hpl_i_neg", [true], true)
  | .ofNat => ("hpl_i_of_nat", [false], true) | .negSucc => ("hpl_i_neg_succ", [false], true)
  | .natAbs => ("hpl_i_nat_abs", [true], false)
  | .tdiv => ("hpl_i_div", [true, true], true) | .tmod => ("hpl_i_mod", [true, true], true)
  | .ediv => ("hpl_i_ediv", [true, true], true) | .emod => ("hpl_i_emod", [true, true], true)
  | .divExact => ("hpl_i_div_exact", [true, true], true)
  | .ofInt t => (s!"hpl_i_{t.sym}_of_int", [true], false)
  | .toInt t => (s!"hpl_i_int{t.sbits}_to_int", [false], true)
  | .decEq => ("hpl_i_eq", [true, true], false) | .decLt => ("hpl_i_lt", [true, true], false)
  | .decLe => ("hpl_i_le", [true, true], false) | .decNonneg => ("hpl_i_nonneg", [true], false)

def _root_.Hpl.AOp.sym? (c : Cont) : AOp → Option String :=
  let s (x : String) : Option String := some (match c with
    | .arr => s!"lean_array_{x}" | .floats => s!"lean_float_array_{x}" | .bytes => s!"lean_byte_array_{x}")
  let arr (x : Option String) : Option String := if c == .arr then x else none
  fun
  | .size => if c == .arr then some "lean_array_get_size" else s "size"
  | .usize => if c == .arr then some "lean_array_size" else some "lean_sarray_size"
  | .get! => s "get" | .get => s "fget" | .uget => s "uget"
  | .set! => s "set" | .set => s "fset" | .uset => s "uset" | .push => s "push"
  | .pop => arr (s "pop") | .swap => arr (s "fswap") | .swapIfInBounds => arr (s "swap")
  | .replicate => arr (some "lean_mk_array")
  | .mkEmpty => some (match c with
    | .arr => "lean_mk_empty_array_with_capacity" | .floats => "lean_mk_empty_float_array" | .bytes => "lean_mk_empty_byte_array")
  | .ugetBor => arr (s "uget_borrowed") | .getBor => arr (s "fget_borrowed") | .getBor! => arr (s "get_borrowed")
  | .append | .reverse | .shrink | .extract | .small _ => none

def _root_.Hpl.NumOp.sym? (t : Num) : NumOp → Option String
  | .add => some "add" | .sub => some "sub" | .mul => some "mul" | .div => some "div" | .mod => some "mod"
  | .shl => some (if t == .nat then "shiftl" else "shift_left") | .shr => some (if t == .nat then "shiftr" else "shift_right")
  | .decEq => some "dec_eq" | .decLt => some "dec_lt" | .decLe => some "dec_le"
  | .land => some "land" | .lor => some "lor" | .xor => some (if t == .nat then "lxor" else "xor")
  | .pow => if t == .nat then some "pow" else none

def _root_.Hpl.IntOp.sym? : IntOp → Option String
  | .add => some "lean_int_add" | .sub => some "lean_int_sub" | .mul => some "lean_int_mul" | .neg => some "lean_int_neg"
  | .ofNat => some "lean_nat_to_int" | .negSucc => some "lean_int_neg_succ_of_nat" | .natAbs => some "lean_nat_abs"
  | .tdiv => some "lean_int_div" | .tmod => some "lean_int_mod" | .ediv => some "lean_int_ediv" | .emod => some "lean_int_emod"
  | .divExact => some "lean_int_div_exact"
  | .ofInt t => if [Num.i8, .i16, .i32, .i64, .isize].contains t then some s!"lean_{t.sym}_of_int" else none
  | .toInt t => if ![Num.i8, .i16, .i32, .i64, .isize].contains t then none else if t == .i64 then some "lean_int64_to_int_sint" else some s!"lean_{t.sym}_to_int"
  | .decEq => some "lean_int_dec_eq" | .decLt => some "lean_int_dec_lt" | .decLe => some "lean_int_dec_le"
  | .decNonneg => some "lean_int_dec_nonneg"

def _root_.Hpl.StrOp.sym : StrOp → String
  | .byteSize => "lean_string_utf8_byte_size" | .length => "lean_string_length" | .getByte => "lean_string_get_byte_fast"
  | .get => "lean_string_utf8_get" | .getFast => "lean_string_utf8_get_fast" | .next => "lean_string_utf8_next"
  | .nextFast => "lean_string_utf8_next_fast" | .atEnd => "lean_string_utf8_at_end" | .push => "lean_string_push"
  | .append => "lean_string_append" | .extract => "lean_string_utf8_extract"

def _root_.Hpl.RefOp.sym? : RefOp → Option String
  | .mk => some "lean_st_mk_ref" | .get => some "lean_st_ref_get" | .take => some "lean_st_ref_take"
  | .put => some "lean_st_ref_put" | .swap => some "lean_st_ref_swap" | .set => none

def _root_.Hpl.PrimOp.sym? : PrimOp → Option String
  | .arr c o => o.sym? c
  | .num t o => if t == .nat || Prim.words.contains t then (o.sym? t).map (s!"lean_{t.sym}_" ++ ·) else none
  | .conv s d =>
    if s == .nat && Prim.words.contains d then some s!"lean_{d.sym}_of_nat"
    else if d == .nat && Prim.unsigned.contains s then some s!"lean_{s.sym}_to_nat"
    else if s != d && Prim.unsigned.contains s && Prim.unsigned.contains d then some s!"lean_{s.sym}_to_{d.sym}"
    else none
  | .int o => o.sym?
  | .float t o =>
    let w := match t with | .f64 => "float" | .f32 => "float32"
    some <| match o with
      | .libm f => f.name ++ (match t with | .f64 => "" | .f32 => "f")
      | .add => s!"lean_{w}_add" | .sub => s!"lean_{w}_sub" | .mul => s!"lean_{w}_mul" | .div => s!"lean_{w}_div"
  | .str o => some o.sym
  | .ref o => o.sym?
  | .markLinear .arr => some "lean_array_mark_linear"
  | .markLinear .sarr => some "lean_sarray_mark_linear"
  | .markLinear .str => some "lean_string_mark_linear"
  | .propagateMark .arr => some "lean_array_propagate_mark"
  | .propagateMark .sarr => some "lean_sarray_propagate_mark"
  | .propagateMark .str => some "lean_string_propagate_mark"
  | .empty _ | .setIfInBounds _ => none

def libmSyms : List String :=
  [FNum.f64, .f32].flatMap fun t => Libm.all.filterMap fun f => PrimOp.sym? (.float t (.libm f))

def markLinearSyms : List String := [Lin.arr, .sarr, .str].filterMap fun k => PrimOp.sym? (.markLinear k)

def leanLibmSyms : List String :=
  Prim.rows.filterMap fun r => match r.op with
    | .float _ (.libm _) => r.op.sym?
    | _ => none

def intExterns : List (String × String × List Bool × Bool) :=
  Prim.intRows.filterMap fun r => match r.op with
    | .int o => o.sym?.map fun s => let (h, ins, res) := o.word; (s, h, ins, res)
    | _ => none

namespace Prim

def intOp? (c : String) : Option IntOp :=
  (intRows.find? (·.op.sym? == some c)).bind fun r => match r.op with
    | .int o => some o
    | _ => none

end Prim

namespace Prim

inductive When where
  | rt | hpl | hplStr
  | bignum (ret : String) (params : List String)
  deriving BEq, Inhabited, Repr

def When.on (hpl rt : Bool) : When → Bool
  | .rt => rt || hpl
  | .hpl | .hplStr => hpl
  | .bignum .. => false

structure Redirect where
  to : Name
  when : When := .rt
  late : Bool := false
  checked : Option Nat := none


def _root_.Hpl.PrimOp.twins : PrimOp → CTwins
  | .arr c o => o.twins c
  | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => {}

def _root_.Hpl.AOp.indexed : AOp → Bool
  | .get! | .get | .uget | .set! | .set | .uset | .swap | .swapIfInBounds => true
  | .size | .usize | .push | .pop | .replicate | .mkEmpty | .append | .reverse | .shrink | .extract | .ugetBor | .getBor | .getBor! | .small _ => false

inductive Report where
  | uniq | bounds | bignum
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Arr where
  | get | set | push | perm | empty
  deriving BEq, DecidableEq, Repr, Inhabited

def _root_.Hpl.PrimOp.big : PrimOp → Bool
  | .num .nat _ => true
  | .int (.ofInt _) | .int (.toInt _) => false
  | .int _ => true
  | .arr .. | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => false

def _root_.Hpl.PrimOp.report (o : PrimOp) : List Report :=
  let w := match o with
    | .arr _ a => a.writes
    | .str .push | .str .append => true
    | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => false
  let b := match o with
    | .arr _ a => a.indexed
    | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => false
  let n := o.big || match o with
    | .conv s d => s == .nat || d == .nat
    | .arr .. | .empty _ | .setIfInBounds _ | .num .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => false
  (if w then [.uniq] else []) ++ (if b then [.bounds] else []) ++ (if n then [.bignum] else [])

def _root_.Hpl.AOp.arr? : AOp → Option Arr
  | .get! | .get | .uget | .getBor! | .getBor | .ugetBor => some .get
  | .set! | .set | .uset => some .set
  | .push => some .push
  | .pop | .swap | .swapIfInBounds => some .perm
  | .mkEmpty => some .empty
  | .size | .usize | .replicate | .append | .reverse | .shrink | .extract | .small _ => none

def _root_.Hpl.AOp.reads (op : AOp) : Bool :=
  op.arr? == some .get || op matches .size | .usize | .small _

def _root_.Hpl.AOp.replayableRead (op : AOp) : Bool :=
  op.reads && op.owned != .get!

def _root_.Hpl.PrimOp.readsArray : PrimOp → Bool
  | .arr _ op => op.reads
  | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => false

def _root_.Hpl.PrimOp.writesArray : PrimOp → Bool
  | .arr _ op => op.writes
  | .setIfInBounds _ | .markLinear .arr | .markLinear .sarr | .propagateMark .arr | .propagateMark .sarr => true
  | .empty _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear .str | .propagateMark .str => false

def _root_.Hpl.PrimOp.arr? : PrimOp → Option Arr
  | .arr .arr a => a.arr?
  | .markLinear .arr => some .perm
  | .markLinear .sarr | .markLinear .str | .propagateMark _ | .arr .. | .empty _ | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ => none

structure Sym where
  sym : String
  op : Option PrimOp := none
  uniq : Option Unique.Entry := none
  redirect : Option Redirect := none
  needs : List Rt.Row := []
  native : Option Name := none
  twins : CTwins := {}
  report : List Report := []
  arr : Option Arr := none
  total : Bool := false
  number : Bool := false

def Sym.ofOp (o : PrimOp) : Sym := { sym := o.sym?.getD "", op := some o, uniq := o.uniq, twins := o.twins, report := o.report, arr := o.arr? }

def Sym.ofC (s : String) (uniq : Option Unique.Entry := none) : Sym := { sym := s, uniq }

def _root_.Hpl.FuseOp.sym : FuseOp → String
  | .faFill => "hpl_fa_fill"
  | .strOfArr => Rt.Row.strOfArray.name
  | .stackLow => "hpl_stack_low"

def _root_.Hpl.FuseOp.uniq? : FuseOp → Option Unique.Entry
  | .faFill | .strOfArr => some ⟨[.borrow], .fresh, .alloc⟩
  | .stackLow => none

def strSyms : List Sym :=
  [{ Sym.ofOp (.str .get) with redirect := some { to := `HplRt.String.get, late := true } },
   { Sym.ofOp (.str .next) with redirect := some { to := `HplRt.String.next, late := true } },
   { Sym.ofOp (.str .push) with redirect := some { to := `HplRt.String.push }, needs := [.utf8Count] },
   { Sym.ofOp (.str .append) with redirect := some { to := `HplRt.String.append }, needs := [.utf8Count] },
   { sym := "lean_string_utf8_extract_fast", redirect := some { to := `HplRt.String.extract } },
   { Sym.ofOp (.str .extract) with redirect := some { to := `HplRt.String.extractRaw }, needs := [.utf8Count] },
   { sym := "lean_string_mk", redirect := some { to := `HplRt.String.mk, when := .hplStr, late := true }, needs := [.strOfArray] },
   { sym := "lean_string_of_usize", redirect := some { to := `HplRt.String.ofUSize, when := .hplStr } },
   { sym := "lean_string_utf8_set", report := [.uniq] },
   { sym := "lean_string_dec_eq", total := true, redirect := some { to := `HplRt.String.decEq, when := .hplStr } },
   { sym := "lean_string_dec_lt", total := true, redirect := some { to := `HplRt.String.lt, when := .hplStr } },
   { sym := "lean_string_utf8_prev", redirect := some { to := `HplRt.String.prev, when := .hplStr } },
   { sym := "lean_string_is_valid_pos", redirect := some { to := `HplRt.String.isValidPos, when := .hplStr } },
   { Sym.ofOp (.str .byteSize) with total := true },
   { Sym.ofOp (.str .length) with total := true },
   { sym := "lean_string_lt", total := true },
   { sym := "lean_string_hash", total := true },
   { sym := "lean_uint64_mix_hash", total := true },
   { sym := "hpl_rt_str_size", uniq := some ⟨[.borrow], .shared, .none⟩ },
   { sym := "hpl_rt_str_length", uniq := some ⟨[.borrow], .shared, .none⟩ },
   { sym := "hpl_rt_str_index", uniq := some ⟨[.borrow, .borrow], .shared, .none⟩ },
   { sym := "hpl_rt_str_bound", uniq := some ⟨[.borrow, .borrow], .shared, .none⟩ },
   { sym := "hpl_rt_str_byte", uniq := some ⟨[.borrow, .borrow], .shared, .none⟩ },
   { sym := Rt.Row.strReserve.name, uniq := some ⟨[.owned, .borrow, .borrow], .excl, .grow⟩, needs := [.strReserve] },
   { sym := "hpl_rt_str_alloc", uniq := some ⟨[.borrow], .fresh, .alloc⟩ },
   { sym := "hpl_rt_str_push_byte", uniq := some ⟨[.target, .borrow], .iff, .none⟩ },
   { sym := Rt.Row.strPushChar.name, uniq := some ⟨[.target, .borrow], .iff, .none⟩, needs := [.strPushChar] },
   { sym := "hpl_rt_str_copy", uniq := some ⟨[.target, .borrow, .borrow, .borrow, .borrow], .iff, .none⟩ },
   { sym := FuseOp.strOfArr.sym, uniq := FuseOp.strOfArr.uniq? }]

def sarrSyms : List Sym :=
  [{ Sym.ofOp (.arr .bytes .push) with redirect := some { to := `HplRt.ByteArray.push, checked := some 0 }, needs := [.baRoom] },
   { sym := "lean_byte_array_copy_slice", redirect := some { to := `HplRt.ByteArray.copySlice, checked := some 2 } },
   { Sym.ofOp (.arr .floats .push) with redirect := some { to := `HplRt.FloatArray.push, checked := some 0 }, needs := [.faRoom] },
   { sym := Rt.Row.baReserve.name, uniq := some ⟨[.owned, .borrow, .borrow], .excl, .grow⟩, needs := [.baReserve] },
   { sym := Rt.Row.faReserve.name, uniq := some ⟨[.owned, .borrow, .borrow], .excl, .grow⟩, needs := [.faReserve] },
   { sym := "hpl_rt_ba_store", uniq := some ⟨[.target, .borrow], .iff, .none⟩ },
   { sym := "hpl_rt_fa_store", uniq := some ⟨[.target, .borrow], .iff, .none⟩ },
   { sym := "hpl_rt_ba_copy", uniq := some ⟨[.target, .borrow, .borrow, .borrow, .borrow], .iff, .none⟩ },
   { sym := FuseOp.faFill.sym, uniq := FuseOp.faFill.uniq? }]

def rtSyms : List Sym :=
  let rt (c : String) (to : Name) : Sym := { sym := c, redirect := some { to, when := .hpl } }
  [rt "lean_array_mk" `HplRt.Array.ofList,
   rt "lean_array_to_list" `HplRt.Array.toList,
   rt "lean_name_eq" `HplRt.Name.eq,
   rt "lean_byte_array_mk" `HplRt.ByteArray.mk,
   rt "lean_byte_array_data" `HplRt.ByteArray.data,
   rt "lean_float_array_mk" `HplRt.FloatArray.mk,
   rt "lean_float_array_data" `HplRt.FloatArray.data,
   rt "lean_float_to_string" `HplRt.Float.toString,
   rt "lean_float32_to_string" `HplRt.Float.toString32]

def ioSyms : List Sym :=
  let io (c : String) (to : Name) : Sym := { sym := c, redirect := some { to, when := .hpl } }
  [io "lean_io_prim_handle_mk" `HplRt.IO.mk,
   io "lean_io_prim_handle_lock" `HplRt.IO.lock,
   io "lean_io_prim_handle_try_lock" `HplRt.IO.tryLock,
   io "lean_io_prim_handle_unlock" `HplRt.IO.unlock,
   io "lean_io_prim_handle_is_tty" `HplRt.IO.isTty,
   io "lean_io_prim_handle_is_eof" `HplRt.IO.isEof,
   io "lean_io_prim_handle_flush" `HplRt.IO.flush,
   io "lean_io_prim_handle_rewind" `HplRt.IO.rewind,
   io "lean_io_prim_handle_truncate" `HplRt.IO.truncate,
   io "lean_io_prim_handle_read" `HplRt.IO.read,
   io "lean_io_prim_handle_write" `HplRt.IO.handleWrite,
   io "lean_io_prim_handle_get_line" `HplRt.IO.getLine,
   io "lean_io_prim_handle_put_str" `HplRt.IO.handlePutStr,
   io "lean_io_mono_ms_now" `HplRt.IO.monoMsNow,
   io "lean_io_mono_nanos_now" `HplRt.IO.monoNanosNow,
   io "lean_io_get_random_bytes" `HplRt.IO.getRandomBytes,
   io "lean_io_getenv" `HplRt.IO.getEnv,
   io "lean_io_app_path" `HplRt.IO.appPath,
   io "lean_io_current_dir" `HplRt.IO.currentDir,
   io "lean_io_realpath" `HplRt.IO.realPath,
   io "lean_io_metadata" `HplRt.IO.metadata,
   io "lean_io_symlink_metadata" `HplRt.IO.symlinkMetadata,
   io "lean_io_create_dir" `HplRt.IO.createDir,
   io "lean_io_remove_dir" `HplRt.IO.removeDir,
   io "lean_io_remove_file" `HplRt.IO.removeFile,
   io "lean_io_rename" `HplRt.IO.rename,
   io "lean_io_read_dir" `HplRt.IO.readDir,
   io "lean_io_timeit" `HplRt.IO.timeit,
   io "lean_io_create_tempfile" `HplRt.IO.createTempFile,
   io "lean_io_create_tempdir" `HplRt.IO.createTempDir,
   io "lean_io_hard_link" `HplRt.IO.hardLink,
   io "lean_chmod" `HplRt.IO.setAccessRights,
   io "lean_get_stdout" `HplRt.Console.getStdout,
   io "lean_get_stderr" `HplRt.Console.getStderr,
   io "lean_get_set_stdout" `HplRt.Console.setStdout,
   io "lean_get_set_stderr" `HplRt.Console.setStderr,
   io "lean_get_stdin" `HplRt.IO.getStdin,
   io "lean_get_set_stdin" `HplRt.IO.setStdin]

def bnSyms : List Sym :=
  let o := "lean_object*"
  let owned := "lean_obj_arg"
  let s := "char const*"
  let bn (k : Sym) (ret : String) (ps : List String) (to : Name) : Sym := { k with redirect := some { to, when := .bignum ret ps }, report := [.bignum], number := (ret == o || ret == "bool") && !ps.contains s }
  [bn (.ofC "lean_nat_big_succ") o [o] `HplRt.Nat.succ,
   bn (.ofC "lean_nat_big_add") o [o, o] `HplRt.Nat.add,
   bn (.ofC "lean_nat_big_sub") o [o, o] `HplRt.Nat.sub,
   bn (.ofC "lean_nat_big_mul") o [o, o] `HplRt.Nat.mul,
   bn (.ofC "lean_nat_overflow_mul") o ["size_t", "size_t"] `HplRt.Nat.overflowMul,
   bn (.ofC "lean_nat_big_eq") "bool" [o, o] `HplRt.Nat.beq,
   bn (.ofC "lean_nat_big_le") "bool" [o, o] `HplRt.Nat.ble,
   bn (.ofC "lean_nat_big_lt") "bool" [o, o] `HplRt.Nat.blt,
   bn (.ofC "lean_big_usize_to_nat") o ["size_t"] `HplRt.Nat.ofUSize,
   bn (.ofC "lean_big_uint64_to_nat") o ["uint64_t"] `HplRt.Nat.ofUInt64,
   bn (.ofC "lean_usize_of_big_nat") "size_t" [o] `HplRt.Nat.toUSize,
   bn (.ofC "lean_uint64_of_big_nat") "uint64_t" [o] `HplRt.Nat.toUInt64,
   bn (.ofC "lean_uint32_of_big_nat") "uint32_t" [o] `HplRt.Nat.toUInt32,
   bn (.ofC "lean_uint16_of_big_nat") "uint16_t" [o] `HplRt.Nat.toUInt16,
   bn (.ofC "lean_uint8_of_big_nat") "uint8_t" [o] `HplRt.Nat.toUInt8,
   bn (.ofC "lean_nat_big_hash") "uint64_t" [o] `HplRt.Nat.hash,
   bn (.ofC "lean_nat_big_div") o [o, o] `HplRt.Nat.div,
   bn (.ofC "lean_nat_big_div_exact") o [o, o] `HplRt.Nat.divExact,
   bn (.ofC "lean_nat_big_mod") o [o, o] `HplRt.Nat.mod,
   bn (.ofC "lean_nat_big_land") o [o, o] `HplRt.Nat.land,
   bn (.ofC "lean_nat_big_lor") o [o, o] `HplRt.Nat.lor,
   bn (.ofC "lean_nat_big_xor") o [o, o] `HplRt.Nat.xor,
   bn (.ofC "lean_nat_big_shiftl") o [o, o] `HplRt.Nat.shiftLeft,
   bn (.ofC "lean_nat_big_shiftr") o [o, o] `HplRt.Nat.shiftRight,
   bn (.ofOp (.num .nat .pow)) o [o, o] `HplRt.Nat.pow,
   bn (.ofC "lean_nat_powmod") o [o, o, o] `HplRt.Nat.powMod,
   bn (.ofC "lean_nat_gcd") o [o, o] `HplRt.Nat.gcd,
   bn (.ofC "lean_nat_log2") o [o] `HplRt.Nat.log2,
   bn (.ofC "lean_cstr_to_nat") o [s] `HplRt.Nat.ofDecimal,
   bn (.ofC "lean_int_big_neg") o [o] `HplRt.Int.neg,
   bn (.ofC "lean_int_big_add") o [o, o] `HplRt.Int.add,
   bn (.ofC "lean_int_big_sub") o [o, o] `HplRt.Int.sub,
   bn (.ofC "lean_int_big_mul") o [o, o] `HplRt.Int.mul,
   bn (.ofC "lean_int_big_div") o [o, o] `HplRt.Int.div,
   bn (.ofC "lean_int_big_div_exact") o [o, o] `HplRt.Int.divExact,
   bn (.ofC "lean_int_big_mod") o [o, o] `HplRt.Int.mod,
   bn (.ofC "lean_int_big_ediv") o [o, o] `HplRt.Int.ediv,
   bn (.ofC "lean_int_big_emod") o [o, o] `HplRt.Int.emod,
   bn (.ofC "lean_int_big_eq") "bool" [o, o] `HplRt.Int.beq,
   bn (.ofC "lean_int_big_le") "bool" [o, o] `HplRt.Int.ble,
   bn (.ofC "lean_int_big_lt") "bool" [o, o] `HplRt.Int.blt,
   bn (.ofC "lean_int_big_nonneg") "bool" [o] `HplRt.Int.nonneg,
   bn (.ofC "lean_cstr_to_int") o [s] `HplRt.Int.ofDecimal,
   bn (.ofC "lean_big_int_to_int") o ["int"] `HplRt.Int.ofInt32,
   bn (.ofC "lean_big_size_t_to_int") o ["size_t"] `HplRt.Int.ofUSize,
   bn (.ofC "lean_big_int64_to_int") o ["int64_t"] `HplRt.Int.ofInt64,
   bn (.ofC "lean_big_int_to_nat") o [owned] `HplRt.Int.toNat,
   bn (.ofC "lean_int8_of_big_int") "int8_t" [o] `HplRt.Int.toInt8,
   bn (.ofC "lean_int16_of_big_int") "int16_t" [o] `HplRt.Int.toInt16,
   bn (.ofC "lean_int32_of_big_int") "int32_t" [o] `HplRt.Int.toInt32,
   bn (.ofC "lean_int64_of_big_int") "int64_t" [o] `HplRt.Int.toInt64,
   bn (.ofC "lean_isize_of_big_int") "ptrdiff_t" [o] `HplRt.Int.toISize,
   { sym := "hpl_rt_nat_size", uniq := some ⟨[.borrow], .shared, .none⟩ },
   { sym := Rt.Row.bnIView.name, uniq := some ⟨[.borrow], .shared, .none⟩ },
   { sym := Rt.Row.bnLimb.name, uniq := some ⟨[.borrow, .borrow], .shared, .none⟩ },
   { sym := Rt.Row.bnSize.name, uniq := some ⟨[.borrow], .shared, .none⟩ },
   { sym := Rt.Row.bnAlloc.name, uniq := some ⟨[.borrow], .fresh, .alloc⟩ },
   { sym := Rt.Row.bnGet.name, uniq := some ⟨[.borrow, .borrow], .shared, .none⟩ },
   { sym := Rt.Row.bnSet.name, uniq := some ⟨[.target, .borrow, .borrow], .excl, .copy⟩, twins := { unchecked := true } },
   { sym := Rt.Row.bnFinish.name, uniq := some ⟨[.target], .excl, .copy⟩ },
   { sym := Rt.Row.bnFinishInt.name, uniq := some ⟨[.target, .borrow], .excl, .copy⟩ },
   { sym := Rt.Row.bnIsNeg.name, uniq := some ⟨[.borrow], .shared, .none⟩ },
   { sym := "lean_nat_big_hash", report := [.bignum], number := true },
   { sym := "lean_nat_extended_gcd", report := [.bignum], number := true },
   { sym := "lean_nat_size_in_bytes", report := [.bignum], number := true },
   { sym := "lean_nat_trailing_zeros", report := [.bignum], number := true },
   { sym := "lean_int_trailing_zeros", report := [.bignum], number := true },
   { sym := "lean_nat_pred", report := [.bignum], number := true },
   { sym := "lean_nat_div_exact", report := [.bignum], number := true },
   { sym := "lean_nat_hash", report := [.bignum], number := true },
   { sym := "lean_usize_of_nat_mk", report := [.bignum] },
   { sym := "lean_uint32_of_nat_mk", report := [.bignum] },
   { sym := "lean_uint64_of_nat_mk", report := [.bignum] }]

def _root_.Hpl.LateOp.sym : LateOp → String
  | .hole => "hpl_late_hole"
  | .note => "hpl_late_note"
  | .fill => "hpl_late_fill"

def _root_.Hpl.LateOp.uniq? : LateOp → Option Unique.Entry
  | .hole => some ⟨[], .fresh, .none⟩
  | .note => some ⟨[.target, .borrow], .iff, .none⟩
  | .fill => some ⟨[.target, .owned, .owned], .iff, .none⟩

def _root_.Hpl.LbOp.sym? : LbOp → Option String
  | .new => some "hpl_lb_new"
  | .snoc => some "hpl_lb_snoc"
  | .done => some "hpl_lb_done"
  | .link => some "hpl_lb_link"
  | .fin => some "hpl_lb_fin"
  | .hole => none

def _root_.Hpl.LbOp.uniq? : LbOp → Option Unique.Entry
  | .new => some ⟨[], .fresh, .none⟩
  | .snoc => some ⟨[.owned, .owned], .fresh, .alloc⟩
  | .done => some ⟨[.owned], .shared, .none⟩
  | .link => some ⟨[.owned, .owned, .borrow], .fresh, .none⟩
  | .fin => some ⟨[.owned, .owned], .shared, .none⟩
  | .hole => none

def lbSyms : List Sym :=
  [LbOp.new, .snoc, .done, .hole, .link, .fin].filterMap fun o => o.sym?.map fun s => { sym := s, uniq := o.uniq? }

def _root_.Hpl.ExclW.roles : ExclW → List Unique.Own
  | .arr c o => .target :: ((((Prim.rows.find? (·.op == .arr c o)).map (·.roles)).getD []).filterMap fun
    | .idx | .idx2 => some .borrow
    | .val => some (if c == .arr then .owned else .borrow)
    | _ => none)
  | .uswap => [.target, .borrow, .borrow]

def _root_.Hpl.ExclOp.uniq? : ExclOp → Option Unique.Entry
  | .test => some ⟨[.borrow], .shared, .none⟩
  | .spare _ => some ⟨[.borrow, .borrow], .shared, .none⟩
  | .ensure _ => some ⟨[.owned], .excl, .copy⟩
  | .uswap => some ⟨[.target, .borrow, .borrow], .excl, .none⟩
  | .write w => some ⟨w.roles, .iff, .none⟩
  | .take .. => none

def _root_.Hpl.ExclOp.arr? : ExclOp → Option Arr
  | .uswap => some .perm
  | .test | .ensure _ | .write _ | .take .. | .spare _ => none

def _root_.Hpl.ExclOp.sym? : ExclOp → Option String
  | .test => some "lean_is_exclusive"
  | .ensure a => some (if a then "hpl_ensure_exclusive_array" else "hpl_ensure_exclusive")
  | .uswap => some "lean_array_uswap"
  | .write _ | .take .. | .spare _ => none

def exclSym (o : ExclOp) (s : Sym := { sym := "" }) : Sym := { s with sym := o.sym?.getD "", uniq := o.uniq?, arr := o.arr? }

def hplSyms : List Sym :=
  [   exclSym .uswap { sym := "", twins := { unchecked := true, selems := true }, report := [.uniq, .bounds] },
   { Sym.ofOp (.propagateMark .arr) with total := true },
   { sym := "lean_array_get_panic", report := [.bounds] },
   exclSym .test,
   exclSym (.ensure false)] ++ lbSyms ++
  [{ sym := LateOp.hole.sym, uniq := LateOp.hole.uniq? },
   { sym := LateOp.note.sym, uniq := LateOp.note.uniq? },
   { sym := LateOp.fill.sym, uniq := LateOp.fill.uniq? },
   { sym := "hpl_par_get_row", uniq := some ⟨[.borrow, .borrow, .borrow], .fresh, .alloc⟩, native := some `LeanerPar.getRow },
   { sym := "hpl_par_set_row", uniq := some ⟨[.target, .borrow, .borrow, .borrow], .oob, .none⟩, native := some `LeanerPar.setRow }]

private def boolConversions : List Sym :=
  words.map fun t => { sym := "lean_bool_to_" ++ t.sym, total := true }

def listed : List Sym := strSyms ++ sarrSyms ++ rtSyms ++ ioSyms ++ bnSyms ++ hplSyms ++ boolConversions

def opSyms : List Sym :=
  (rows.foldl (fun (acc : List Sym) r =>
    match r.op.sym? with
    | none => acc
    | some s => if listed.any (·.sym == s) || acc.any (·.sym == s) then acc
    else { sym := s, op := some r.op, uniq := r.op.uniq, twins := r.op.twins, report := r.op.report, arr := r.op.arr? } :: acc) []).reverse

def syms : List Sym := listed ++ opSyms

def symTab : Std.HashMap String Sym := syms.foldl (fun m r => if m.contains r.sym then m else m.insert r.sym r) {}

def bySym? (c : String) : Option Sym := symTab[c]?

def uniq? (c : String) : Option Unique.Entry := (bySym? c).bind (·.uniq)

def redirects (p : When → Bool) : List (String × Name) :=
  syms.filterMap fun r => r.redirect.bind fun d => if p d.when then some (r.sym, d.to) else none

def redirect? (p : When → Bool) (c : String) : Option Name := (redirects p).lookup c

def late (c : String) : Bool := (bySym? c).any (·.redirect.any (·.late))

def checked : List (String × Nat) := syms.filterMap fun r => r.redirect.bind fun d => d.checked.map (r.sym, ·)

def checkedDefs : List Name := syms.filterMap fun r => r.redirect.bind fun d => d.checked.map fun _ => d.to

def bignum : List (String × String × List String × Name) :=
  syms.filterMap fun r => r.redirect.bind fun d => match d.when with
    | .bignum ret ps => some (r.sym, ret, ps, d.to)
    | _ => none

def bignumRenames (sfx : String) : List (String × String) := bignum.map fun (c, _, _, _) => (c, s!"hpl_bn_{c}_{sfx}")

def bignumMacros (sfx : String) : String := String.join ((bignumRenames sfx).map fun (c, t) => s!"#define {c} {t}\n")

def rtRowTab : Std.HashMap String (List Rt.Row) :=
  syms.foldl (fun m r => if r.needs.isEmpty then m else m.insert r.sym (m.getD r.sym [] ++ r.needs)) {}

def rtRows (c : String) : List Rt.Row := rtRowTab.getD c []

def nativeTab : Std.HashMap Name String :=
  syms.foldl (fun m r => match r.native with
    | some f => if m.contains f then m else m.insert f r.sym
    | none => m) {}

def native? (f : Name) : Option String := nativeTab[f]?

def rowBySym : Std.HashMap String Row :=
  rows.foldl (fun m r => match r.op.sym? with
    | some s => if m.contains s then m else m.insert s r
    | none => m) {}

def rowBySym? (c : String) : Option Row := rowBySym[c]?

def opBySym? (c : String) : Option PrimOp := (rowBySym? c).map (·.op)

def _root_.Hpl.ExtFn.standardOp? (e : ExtFn) : Option PrimOp :=
  match e.kind with
  | .standard s => opBySym? s
  | _ => none

def Row.cArg? (r : Row) (k : Role) : Option Nat := (r.roles.filter (· != .ty)).idxOf? k

def arrKind? (c : String) : Option Arr := (bySym? c).bind (·.arr)

def total (c : String) : Bool := (bySym? c).any (·.total)

def number (c : String) : Bool := (opBySym? c).any PrimOp.big || (bySym? c).any (·.number)

def twinsOf (c : String) : CTwins := ((bySym? c).map (·.twins)).getD {}

def sElems? (c : String) : Option (Nat × String) :=
  if !(twinsOf c).selems then none else
  match opBySym? c with
  | some (.arr .arr o) =>
    if o.borrow == o then some (0, s!"hpl_array_{c.drop 11}_s")
    else (PrimOp.sym? (.arr .arr o.borrow)).map ((o.arrayArg.getD 0), ·)
  | _ => some (0, s!"hpl_array_{c.drop 11}_s")

end Prim

structure OpSig where
  name : Name
  params : List ExtParam
  ret : Ty

def ExtParam.actualArgs (xs : List α) (ps : List ExtParam) : List α :=
  (xs.zip ps).filterMap fun (x, p) => if p.erased then none else some x

def OpSig.ext (s : OpSig) (kind : ExtKind) : ExtFn :=
  { name := s.name, params := s.params, ret := s.ret, kind }

def OpSig.param (ty : Ty) (borrow : Bool := false) : ExtParam :=
  { ty, borrow, erased := false }

def OpSig.coerceArg (p : ExtParam) (t : Place.TL) (defOf : Option Expr) (x : Operand) : Operand ⊕ Expr :=
  if Ty.sameRep t.lay p.ty then .inl x else
  let cv : Conv := { src := t.lay, dst := p.ty }
  match defOf with
  | some (.conv c z) =>
    if cv.inverts (cv.kind t.key) c (c.kind t.key) then .inl z else .inr (.conv cv x)
  | _ => .inr (.conv cv x)

def OpSig.coerce (s : OpSig) (layoutOf : Var → Option Place.TL) (defOf : Var → Option Expr) (next : Var) (xs : List Operand) :
    List (Var × Place.TL × Bool × Expr) × List Operand :=
  let rec go : List ExtParam → List Operand → List (Var × Place.TL × Bool × Expr) → List Operand → List (Var × Place.TL × Bool × Expr) × List Operand
    | p :: ps, x :: xs, pre, out =>
      match (if p.erased then none else layoutOf x.var) with
      | some t =>
        match OpSig.coerceArg p t (defOf x.var) x with
        | .inl y => go ps xs pre (out ++ [y])
        | .inr e => go ps xs (pre ++ [(next + pre.length, t.produced p.ty, false, e)]) (out ++ [Operand.of (next + pre.length)])
      | none => go ps xs pre (out ++ [x])
    | _, xs, pre, out => (pre, out ++ xs)
  go s.params xs [] []

def LateOp.sig : LateOp → OpSig
  | .hole => ⟨`_hpl_late_hole, [], .obj⟩
  | .note => ⟨`_hpl_late_note, [OpSig.param .obj, OpSig.param .usize], .obj⟩
  | .fill => ⟨`_hpl_late_fill, [OpSig.param .obj, OpSig.param .obj, OpSig.param .obj], .obj⟩

def LateOp.ext (o : LateOp) : ExtFn :=
  let e := o.sig.ext (.standard o.sym)
  match (HplOp.late o).place with
  | some (tvars, lparams, r) => { e with tvars, lparams, lret := some r }
  | none => e

def FuseOp.sig : FuseOp → OpSig
  | .faFill => ⟨`_hpl_fa_fill, [OpSig.param .obj true, OpSig.param .f64], .obj⟩
  | .strOfArr => ⟨`_hpl_str_of_arr, [OpSig.param .obj true], .obj⟩
  | .stackLow => ⟨`_hpl_stack_low, [], .bool⟩

def FuseOp.ext (o : FuseOp) : ExtFn := o.sig.ext (.standard o.sym)

def lbTy : Ty := .struct .lb (Layout.structRec 0 [(.obj 0, .obj), (.usize 1, .usize)])

def Place.TL.lbFrame : Place.TL := Place.TL.stated Ty.Lean.lbFrameTy lbTy

def LbOp.sig : LbOp → OpSig
  | .new => ⟨`_hpl_lb_new, [], lbTy⟩
  | .snoc => ⟨`_hpl_lb_snoc, [OpSig.param lbTy, OpSig.param .obj], lbTy⟩
  | .done => ⟨`_hpl_lb_done, [OpSig.param lbTy], .obj⟩
  | .hole => ⟨`_hpl_lb_hole, [], .obj⟩
  | .link => ⟨`_hpl_lb_link, [OpSig.param lbTy, OpSig.param .obj, OpSig.param .usize], lbTy⟩
  | .fin => ⟨`_hpl_lb_fin, [OpSig.param lbTy, OpSig.param .obj], .obj⟩

def LbOp.ext (o : LbOp) : ExtFn :=
  o.sig.ext (match o.sym? with
    | some s => .standard s
    | none => .inline "lean_box(0)")

def DropWin.mask (w : DropWin) : Nat := Gear.Bits.maskOf w.slots

def DropOp.sig : DropOp → OpSig
  | .excl => ⟨`_hpl_drop_excl, [OpSig.param .obj true], .bool⟩
  | .get => ⟨`_hpl_drop_get, [OpSig.param .obj true, OpSig.param .usize], .obj⟩
  | .owned => ⟨`_hpl_drop_owned, [OpSig.param .obj true], .bool⟩
  | .free pool => ⟨if pool then `_hpl_drop_free else `_hpl_drop_freem, [OpSig.param .obj, OpSig.param .usize], .u8⟩
  | .moveout w =>
    let name := Name.mkSimple s!"_hpl_moveout_{w.objs}_{w.bytes}_{w.mask}{if w.spine then "_u" else ""}{if w.pool then "" else "_m"}"
    ⟨name, OpSig.param .obj :: List.replicate w.moved (OpSig.param .obj true), .u8⟩

def DropOp.uniq? : DropOp → Option Unique.Entry
  | .excl | .get | .owned | .free _ | .moveout _ => none

def CatOp.arity (o : CatOp) : Nat :=
  (o.leaves.flatMap fun | .slice a lo hi _ => [a, lo, hi] | .get a i d => [a, i, d] | .elem x => [x]).foldl (fun n i => max n (i + 1)) (if o.own then 1 else 0)

def CatOp.shape (o : CatOp) : String :=
  (if o.own then "o" else "b") ++ (if o.rotl.isSome then "f" else "") ++ String.join (o.leaves.map fun
    | .slice a lo hi r => s!"{if r then "R" else "S"}{a + 1}{lo + 1}{hi + 1}"
    | .get a i d => s!"G{a + 1}{i + 1}{d + 1}"
    | .elem x => s!"E{x + 1}")

def CatOp.sym (o : CatOp) : String := if o.rotl.isSome then "hpl_arr_rotl" else "hpl_arr_cat"

def CatOp.roles (o : CatOp) : List Unique.Own :=
  (List.range o.arity).map fun i => if o.own && i == 0 then .target else .retain

def CatOp.uniq? (o : CatOp) : Option Unique.Entry := some ⟨o.roles, .excl, .alloc⟩

def CatOp.sig (o : CatOp) : OpSig :=
  ⟨.str `_hpl_cat o.shape, o.roles.map (fun r => OpSig.param .obj (r == .retain)), .obj⟩

def ExclW.sym : ExclW → String
  | .arr c o => (PrimOp.sym? (.arr c o)).getD ""
  | .uswap => (ExclOp.uswap.sym?).getD ""

def ExclOp.sig (o : ExclOp) : OpSig := ⟨o.name, o.params, o.ret⟩

def CloOp.sig (o : CloOp) : OpSig := ⟨o.ext.name, o.ext.params, o.ext.ret⟩

def CloOp.uniq? : CloOp → Option Unique.Entry
  | .get _ | .keep | .test .. => some ⟨[.borrow], .shared, .none⟩
  | .call _ => none

def ExclOp.standard? : ExclOp → Option String
  | .test => none
  | o => o.sym?

def ExclOp.ext (o : ExclOp) : ExtFn :=
  o.sig.ext ((o.standard?.map ExtKind.standard).getD (.inline ""))

def HplOp.standard? : HplOp → Option String
  | .excl o => o.standard?
  | .late o => some o.sym
  | .fuse o => some o.sym
  | .lb o => o.sym?
  | .arr .. | .drop _ | .cat _ | .clo _ => none

def HplOp.sig? : HplOp → Option OpSig
  | .arr .. => none
  | .excl o => some o.sig
  | .late o => some o.sig
  | .fuse o => some o.sig
  | .lb o => some o.sig
  | .drop o => some o.sig
  | .cat o => some o.sig
  | .clo o => some o.sig

def HplOp.kind? (o : HplOp) : Option ExtKind := match o with
  | .clo c => some c.ext.kind
  | _ => catchall% o.standard?.map ExtKind.standard

def HplOp.uniq? : HplOp → Option Unique.Entry
  | .arr .. => none
  | .excl o => o.uniq?
  | .late o => o.uniq?
  | .fuse o => o.uniq?
  | .lb o => o.uniq?
  | .drop o => o.uniq?
  | .cat o => o.uniq?
  | .clo o => o.uniq?

def HplOp.arr? : HplOp → Option Prim.Arr
  | .excl o => o.arr?
  | .arr .. | .late _ | .fuse _ | .lb _ | .drop _ | .cat _ | .clo _ => none

def HplOp.name? (o : HplOp) : Option Name := o.sig?.map (·.name)

def HplOp.what (o : HplOp) : String := match o.name? with
  | some f => s!"`{f}`"
  | none => "an array op"

end Hpl
