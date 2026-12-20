module

public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

public section

namespace Gear.CText
open Std

@[inline] def idStart (x : UInt8) : Bool := (x ≥ 65 && x ≤ 90) || (x ≥ 97 && x ≤ 122) || x == 95

@[inline] def idChar (x : UInt8) : Bool := idStart x || (x ≥ 48 && x ≤ 57)

@[inline] def idCharC (c : Char) : Bool := c.toNat < 128 && idChar c.toNat.toUInt8

def isIdent (s : String) : Bool := !s.isEmpty && !s.front.isDigit && s.all idCharC

def asIdent (s : String) : String := String.ofList (s.toList.map fun c => if idCharC c then c else '_')

def isLeanSym (s : String) : Bool := s.startsWith "lean_" || s.startsWith "l_"

def familyPrefixes : List (String × String) := [
  ("hpl_i_", "int"), ("hpl_n_", "int"),
  ("hpl_array_", "array"), ("hpl_u_lean_", "array"), ("hpl_nc_", "array"), ("hpl_ensure_", "array"), ("hpl_copy_array", "array"),
  ("hpl_scan_words", "array"), ("hpl_small_elems", "array"), ("hpl_fa_fill", "array"), ("hpl_par_get_row", "array"), ("hpl_par_set_row", "array"),
  ("hpl_dec", "release"), ("hpl_release", "release"), ("hpl_abuf_", "release"), ("hpl_dq", "release"), ("hpl_pool", "release"),
  ("hpl_drain", "release"), ("hpl_alloc_ctor", "release"),
  ("hpl_lb", "pass"), ("hpl_late_", "pass"), ("hpl_is_late", "pass"), ("hpl_seg", "pass"), ("hpl_arr_", "pass"),
  ("hpl_cv", "per-type"), ("hpl_ft_", "per-type"),
  ("hpl_utf8_count", "string"), ("hpl_str_append_range", "string"), ("hpl_string_of_array", "string"),
  ("hpl_box_reuse_", "reuse"),
  ("hpl_start", "startup"), ("hpl_stagger", "startup"), ("hpl_thp", "startup"),
  ("hpl_mem_", "boundary"), ("hpl_raw_", "boundary"), ("hpl_u128", "boundary"), ("hpl_rt_", "boundary"), ("hpl_u_hpl_rt_", "boundary"),
  ("hpl_alloc", "boundary"), ("hpl_free", "boundary"), ("hpl_usable", "boundary"), ("hpl_thread_", "boundary"),
  ("hpl_f32_of_bits", "boundary"), ("hpl_f64_of_bits", "boundary"),
  ("lean_", "lean.h"), ("l_", "lean-lib"), ("lp_", "lean-lib")]

def familyOrder : List String :=
  ["int", "array", "release", "pass", "per-type", "string", "reuse", "boundary", "startup", "lean.h", "lean-lib", "hpl-other", "c-form"]

def family (s : String) : Option String :=
  if s.startsWith "hpl_" && (s.toList.drop 4).head?.any ("satv".contains ·) && (s.toList.drop 5).head?.any Char.isDigit then some "per-type"
  else match familyPrefixes.foldl (fun best (p, k) =>
      if s.startsWith p && best.all (·.1.length < p.length) then some (p, k) else best) none with
    | some (_, k) => some k
    | none => if s.startsWith "hpl_" then some "hpl-other" else none

def hexW (width : Nat) (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (width - ds.length) '0' ++ ds)

def hex (n : Nat) : String := hexW 0 n

def hex16 (h : UInt64) : String := hexW 16 h.toNat

def cString (s : String) : String :=
  s.toUTF8.foldl (init := "") fun r b =>
    r ++ if b == 34 then "\\\"" else if b == 92 then "\\\\"
      else if b >= 32 && b < 127 && b != 63 then String.singleton (Char.ofNat b.toNat)
      else "\\" ++ String.ofList [Char.ofNat (48 + b.toNat / 64), Char.ofNat (48 + b.toNat / 8 % 8), Char.ofNat (48 + b.toNat % 8)]

def cLit (s : String) : String := "\"" ++ cString s ++ "\""

def f64Lit (b : UInt64) : Option String :=
  let sign := if b >>> 63 == 1 then "-" else ""
  let e := ((b >>> 52) &&& 0x7ff).toNat
  let m := (b &&& 0xfffffffffffff).toNat
  if e == 0x7ff then (if m == 0 then some s!"({sign}__builtin_inf())" else none)
  else if e == 0 then some s!"{sign}0x0.{hexW 13 m}p-1022"
  else some s!"{sign}0x1.{hexW 13 m}p{Int.ofNat e - 1023}"

def f32Lit (b : UInt32) : Option String :=
  let sign := if b >>> 31 == 1 then "-" else ""
  let e := ((b >>> 23) &&& 0xff).toNat
  let m := (b &&& 0x7fffff).toNat
  if e == 0xff then (if m == 0 then some s!"({sign}__builtin_inff())" else none)
  else if e == 0 then some s!"{sign}0x0.{hexW 6 (m <<< 1)}p-126f"
  else some s!"{sign}0x1.{hexW 6 (m <<< 1)}p{Int.ofNat e - 127}f"

def limbs64 (n : Nat) : List Nat :=
  if h : n = 0 then [] else n % 2 ^ 64 :: limbs64 (n / 2 ^ 64)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

end Gear.CText
