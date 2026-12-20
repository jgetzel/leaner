module

public import Lean.Data.Name
public import Std.Data.HashMap.Basic

public section

namespace Hpl.Prim

open Lean

def redArgTag : String := "_redArg"
def atTag : String := "_at_"
def specTag : String := "spec_"

def redArg (f : Name) : Name := .str f redArgTag

def redArgOf? : Name → Option Name
  | .str p s => if s == redArgTag then some p else none
  | _ => none

def isRedArg (f : Name) : Bool := (redArgOf? f).isSome

def base (f : Name) : Name := (redArgOf? f).getD f

def isSpecTag (s : String) : Bool := s.startsWith specTag

def specOf? (n : Name) : Option Name :=
  let cs := n.components
  (cs.findIdx? (· == Name.mkSimple atTag)).map fun i => (cs.take i).foldl (· ++ ·) .anonymous

def specOrigin (n : Name) : Name :=
  match specOf? n with
  | some p => if p.isAnonymous then n else p
  | none => n

def specIn (l n : Name) : Bool := (Name.str l atTag).isPrefixOf n

def atHosts (n : Name) : List String :=
  let parts := n.components.map (·.toString)
  (parts.zip parts.tail).filterMap fun (a, c) => if a == atTag then some c else none

def hostedIn (host n : Name) : Bool := (n.toString.splitOn s!"{atTag}.{host}.").length > 1

def specText (s : String) : Bool := (s.splitOn atTag).length > 1 || (s.splitOn ("." ++ specTag)).length > 1

def redArgText (s : String) : Bool := (s.splitOn redArgTag).length > 1

structure Origin where
  base : Name
  pos : List (Option Nat)
  deriving Repr, Inhabited, BEq

def Origin.argOf? (o : Origin) (k : Nat) : Option Nat := o.pos.idxOf? (some k)

end Hpl.Prim

namespace Hpl

inductive AOp where
  | size | usize | get! | get | uget | set! | set | uset | push | pop | swap | swapIfInBounds
  | replicate | mkEmpty | append | reverse
  | shrink | extract
  | ugetBor | getBor | getBor!
  | small (m : Nat)
  deriving Repr, Inhabited, BEq

inductive AOp.Access where
  | none
  | read (i : Nat)
  | write (i : Nat)

@[inline] def AOp.access : AOp → AOp.Access
  | .replicate | .mkEmpty => .none
  | .get! | .getBor! => .read 1
  | .size | .usize | .get | .uget | .extract | .ugetBor | .getBor | .small _ => .read 0
  | .set! | .set | .uset | .swap | .swapIfInBounds | .push | .pop | .append | .reverse | .shrink => .write 0

@[inline] def AOp.arrayArg (op : AOp) : Option Nat := match op.access with
  | .none => none
  | .read i | .write i => some i

@[inline] def AOp.writeArg (op : AOp) : Option Nat := match op.access with
  | .write i => some i
  | .none | .read _ => none

@[inline] def AOp.writes (op : AOp) : Bool := op.writeArg.isSome

@[inline] def AOp.target? {α : Type} (op : AOp) (args : List α) : Option α :=
  op.writeArg.bind (args[·]?)

def AOp.storedArg : AOp → Option Nat
  | .set! | .set | .uset => some 2
  | .push | .replicate => some 1
  | .size | .usize | .get! | .get | .uget | .pop | .swap | .swapIfInBounds | .mkEmpty | .append | .reverse
  | .shrink | .extract | .ugetBor | .getBor | .getBor! | .small _ => none

def AOp.total : AOp → Bool
  | .push | .uget | .uset | .size | .usize | .mkEmpty => true
  | .get! | .get | .set! | .set | .pop | .swap | .swapIfInBounds | .replicate | .append | .reverse | .shrink | .extract
  | .ugetBor | .getBor | .getBor! | .small _ => false

def AOp.owned : AOp → AOp
  | .ugetBor => .uget | .getBor => .get | .getBor! => .get!
  | o => o

inductive Cont where
  | arr | floats | bytes
  deriving Repr, Inhabited, BEq, DecidableEq

inductive Num where
  | nat | u8 | u16 | u32 | u64 | usize | i8 | i16 | i32 | i64 | isize | f32
  deriving Repr, Inhabited, BEq, DecidableEq

def Num.name : Num → Lean.Name
  | .nat => `Nat | .u8 => `UInt8 | .u16 => `UInt16 | .u32 => `UInt32 | .u64 => `UInt64 | .usize => `USize
  | .i8 => `Int8 | .i16 => `Int16 | .i32 => `Int32 | .i64 => `Int64 | .isize => `ISize | .f32 => `Float32

def Num.sbits : Num → Nat
  | .i8 => 8 | .i16 => 16 | .i32 => 32
  | .nat | .u8 | .u16 | .u32 | .u64 | .usize | .i64 | .isize | .f32 => 64

inductive NumOp where
  | add | sub | mul | div | mod | shl | shr | pow | decEq | decLt | decLe | land | lor | xor
  deriving Repr, Inhabited, BEq, DecidableEq

def NumOp.assoc : NumOp → Bool
  | .add | .mul | .land | .lor | .xor => true
  | .sub | .div | .mod | .shl | .shr | .pow | .decEq | .decLt | .decLe => false

inductive IntOp where
  | add | sub | mul | neg | tdiv | tmod | ediv | emod | divExact | decEq | decLt | decLe | decNonneg
  | ofNat | negSucc | natAbs | ofInt (t : Num) | toInt (t : Num)
  deriving Repr, Inhabited, BEq

inductive FNum where
  | f64 | f32
  deriving Repr, Inhabited, BEq, DecidableEq

inductive Libm where
  | sin | cos | tan | asin | acos | atan | atan2 | sinh | cosh | tanh | asinh | acosh | atanh | exp | exp2
  | expm1 | log | log2 | log10 | log1p | pow | cbrt | erf | erfc | tgamma | lgamma | hypot
  deriving Repr, Inhabited, BEq, DecidableEq

def Libm.all : List Libm :=
  [.sin, .cos, .tan, .asin, .acos, .atan, .atan2, .sinh, .cosh, .tanh, .asinh, .acosh, .atanh, .exp, .exp2,
   .expm1, .log, .log2, .log10, .log1p, .pow, .cbrt, .erf, .erfc, .tgamma, .lgamma, .hypot]

def Libm.name : Libm → String
  | .sin => "sin" | .cos => "cos" | .tan => "tan" | .asin => "asin" | .acos => "acos" | .atan => "atan" | .atan2 => "atan2"
  | .sinh => "sinh" | .cosh => "cosh" | .tanh => "tanh" | .asinh => "asinh" | .acosh => "acosh" | .atanh => "atanh"
  | .exp => "exp" | .exp2 => "exp2" | .expm1 => "expm1" | .log => "log" | .log2 => "log2" | .log10 => "log10"
  | .log1p => "log1p" | .pow => "pow" | .cbrt => "cbrt" | .erf => "erf" | .erfc => "erfc" | .tgamma => "tgamma"
  | .lgamma => "lgamma" | .hypot => "hypot"

def Libm.binary : Libm → Bool
  | .atan2 | .pow | .hypot => true
  | .sin | .cos | .tan | .asin | .acos | .atan | .sinh | .cosh | .tanh | .asinh | .acosh | .atanh | .exp | .exp2
  | .expm1 | .log | .log2 | .log10 | .log1p | .cbrt | .erf | .erfc | .tgamma | .lgamma => false

def Libm.inLean : Libm → Bool
  | .expm1 | .log1p | .erf | .erfc | .tgamma | .lgamma | .hypot => false
  | .sin | .cos | .tan | .asin | .acos | .atan | .atan2 | .sinh | .cosh | .tanh | .asinh | .acosh | .atanh | .exp | .exp2
  | .log | .log2 | .log10 | .pow | .cbrt => true

inductive FloatOp where
  | add | sub | mul | div
  | libm (f : Libm)
  deriving Repr, Inhabited, BEq, DecidableEq

inductive StrOp where
  | byteSize | length | getByte | get | getFast | next | nextFast | atEnd | push | append | extract
  deriving Repr, Inhabited, BEq, DecidableEq

inductive RefOp where
  | mk | get | take | put | set | swap
  deriving Repr, Inhabited, BEq, DecidableEq

inductive Lin where
  | arr | sarr | str
  deriving Repr, Inhabited, BEq, DecidableEq

inductive PrimOp where
  | arr (c : Cont) (op : AOp)
  | empty (c : Cont)
  | setIfInBounds (c : Cont)
  | num (t : Num) (op : NumOp)
  | conv (src dst : Num)
  | int (op : IntOp)
  | float (t : FNum) (op : FloatOp)
  | str (op : StrOp)
  | ref (op : RefOp)
  | markLinear (k : Lin)
  | propagateMark (k : Lin)
  deriving Repr, Inhabited, BEq

def PrimOp.total : PrimOp → Bool
  | .arr c o => o.total || (c == .arr && o == .get)
  | .empty _ => true
  | .setIfInBounds _ | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => false

namespace Prim

open Lean

inductive Forms where
  | plain | redArg | both
  deriving Repr, Inhabited, BEq

inductive Role where
  | ty | dflt | arr | arr2 | idx | idx2 | val | prf | cap | lhs | rhs | str | pos | pos2 | ref
  deriving Repr, Inhabited, BEq, DecidableEq

structure Row where
  name : Name
  op : PrimOp
  roles : List Role
  forms : Forms := .plain
  deriving Repr, Inhabited

def Row.fires (r : Row) (f : Name) : Bool :=
  match r.forms with
  | .plain => f == r.name
  | .redArg => f == redArg r.name
  | .both => base f == r.name

def Row.names (r : Row) : List Name := [r.name, redArg r.name].filter r.fires

def Row.layout (r : Row) (f : Name) : List Role := if isRedArg f then r.roles.filter (· != .ty) else r.roles

def Row.arg? (r : Row) (k : Role) : Option Nat := r.roles.idxOf? k

def Row.arr? (r : Row) : Option Cont :=
  match r.op with
  | .arr c _ | .empty c | .setIfInBounds c => some c
  | .num .. | .conv .. | .int _ | .float .. | .str _ | .ref _ | .markLinear _ | .propagateMark _ => none

def ext (c : Cont) (n : Name) (op : AOp) (roles : List Role) : Row :=
  { name := n, op := .arr c op, roles := if c == .arr then .ty :: roles else roles }

def sarr (c : Cont) : List Row :=
  let n (s : String) : Name := .str (if c == .floats then `FloatArray else `ByteArray) s
  [ext c (n "size") .size [.arr], ext c (n "usize") .usize [.arr],
   ext c (n "get!") .get! [.arr, .idx], ext c (n "get") .get [.arr, .idx, .prf],
   ext c (n "uget") .uget [.arr, .idx, .prf],
   ext c (n "set!") .set! [.arr, .idx, .val], ext c (n "set") .set [.arr, .idx, .val, .prf],
   ext c (n "uset") .uset [.arr, .idx, .val, .prf],
   ext c (n "push") .push [.arr, .val],
   ext c (n "emptyWithCapacity") .mkEmpty [.cap]]

def words : List Num := [.u8, .u16, .u32, .u64, .usize, .i8, .i16, .i32, .i64, .isize]

def unsigned : List Num := [.u8, .u16, .u32, .u64, .usize]

def numRow (t : Num) (n : String) (op : NumOp) : Row :=
  { name := .str t.name n, op := .num t op, roles := [.lhs, .rhs] }

def numRows (t : Num) : List Row :=
  [numRow t "add" .add, numRow t "sub" .sub, numRow t "mul" .mul, numRow t "div" .div,
   numRow t "mod" .mod, numRow t "shiftLeft" .shl, numRow t "shiftRight" .shr,
   numRow t "decEq" .decEq, numRow t "decLt" .decLt, numRow t "decLe" .decLe,
   numRow t "land" .land, numRow t "lor" .lor, numRow t "xor" .xor] ++
  if t == .nat then [numRow t "pow" .pow] else []

def convRow (src dst : Num) (n : Name) : Row := { name := n, op := .conv src dst, roles := [.val] }

def convRows : List Row :=
  words.map (fun t => convRow .nat t (.str t.name "ofNat")) ++
  unsigned.map (fun t => convRow t .nat (.str t.name "toNat")) ++
  unsigned.flatMap fun s => (unsigned.filter (· != s)).map fun d => convRow s d (.str s.name s!"to{d.name}")

def strRow (n : Name) (op : StrOp) (roles : List Role) : Row := { name := n, op := .str op, roles }

def strRows : List Row :=
  [strRow `String.utf8ByteSize .byteSize [.str],
   strRow `String.length .length [.str],
   strRow `String.Internal.length .length [.str],
   strRow `String.getUTF8Byte .getByte [.str, .idx, .prf],
   strRow `String.Pos.Raw.get .get [.str, .pos],
   strRow `String.Internal.get .get [.str, .pos],
   strRow `String.Pos.Raw.get' .getFast [.str, .pos, .prf],
   strRow `String.decodeChar .getFast [.str, .pos, .prf],
   strRow `String.get' .getFast [.str, .pos, .prf],
   strRow `String.Pos.Raw.next .next [.str, .pos],
   strRow `String.Internal.next .next [.str, .pos],
   strRow `String.Pos.Raw.next' .nextFast [.str, .pos, .prf],
   strRow `String.Pos.next .nextFast [.str, .pos, .prf],
   strRow `String.Pos.Raw.atEnd .atEnd [.str, .pos],
   strRow `String.Internal.atEnd .atEnd [.str, .pos],
   strRow `String.push .push [.str, .val],
   strRow `String.append .append [.lhs, .rhs],
   strRow `String.Pos.Raw.extract .extract [.str, .pos, .pos2]]

def intRow (n : Name) (o : IntOp) (roles : List Role) : Row := { name := n, op := .int o, roles }

def intRows : List Row :=
  let bin (n : Name) (o : IntOp) : Row := intRow n o [.lhs, .rhs]
  let signed : List Num := [.i8, .i16, .i32, .i64, .isize]
  [bin `Int.add .add, bin `Int.sub .sub, bin `Int.mul .mul, intRow `Int.neg .neg [.val],
   intRow `Int.ofNat .ofNat [.val], intRow `Int.negSucc .negSucc [.val],
   intRow `Int.natAbs .natAbs [.val],
   bin `Int.tdiv .tdiv, bin `Int.tmod .tmod, bin `Int.ediv .ediv, bin `Int.emod .emod,
   intRow `Int.divExact .divExact [.lhs, .rhs, .prf]] ++
  signed.map (fun t => intRow (.str t.name "ofInt") (.ofInt t) [.val]) ++
  signed.map (fun t => intRow (.str t.name "toInt") (.toInt t) [.val]) ++
  [bin `Int.decEq .decEq, bin `Int.decLt .decLt, bin `Int.decLe .decLe,
   intRow `Int.decNonneg .decNonneg [.val]]

def floatRows : List Row :=
  [(FNum.f64, `Float), (FNum.f32, `Float32)].flatMap fun (t, n) =>
    [("add", FloatOp.add), ("sub", .sub), ("mul", .mul), ("div", .div)].map (fun (o, op) =>
      { name := .str n o, op := .float t op, roles := [.lhs, .rhs] }) ++
    (Libm.all.filter Libm.inLean).map fun f =>
      { name := .str n f.name, op := .float t (.libm f), roles := if f.binary then [.lhs, .rhs] else [.val] }

def linRows : List Row :=
  [{ name := `Array.markLinear, op := .markLinear .arr, roles := [.ty, .arr] },
   { name := `ByteArray.markLinear, op := .markLinear .sarr, roles := [.arr] },
   { name := `FloatArray.markLinear, op := .markLinear .sarr, roles := [.arr] },
   { name := `String.markLinear, op := .markLinear .str, roles := [.str] },
   { name := `Array.propagateMark, op := .propagateMark .arr, roles := [.ty, .ty, .arr, .arr2] },
   { name := `ByteArray.propagateMark, op := .propagateMark .sarr, roles := [.arr, .arr2] },
   { name := `FloatArray.propagateMark, op := .propagateMark .sarr, roles := [.arr, .arr2] },
   { name := `String.propagateMark, op := .propagateMark .str, roles := [.lhs, .rhs] }]

def refRows : List Row :=
  [{ name := `ST.Prim.mkRef, op := .ref .mk, roles := [.ty, .ty, .val] },
   { name := `ST.Prim.Ref.get, op := .ref .get, roles := [.ty, .ty, .ref] },
   { name := `ST.Prim.Ref.take, op := .ref .take, roles := [.ty, .ty, .ref] },
   { name := `ST.Prim.Ref.put, op := .ref .put, roles := [.ty, .ty, .ref, .val] },
   { name := `ST.Prim.Ref.swap, op := .ref .swap, roles := [.ty, .ty, .ref, .val] }]

def externRows : List Row :=
  [ext .arr `Array.size .size [.arr], ext .arr `Array.usize .usize [.arr],
   ext .arr `Array.get!Internal .get! [.dflt, .arr, .idx],
   ext .arr `Array.getInternal .get [.arr, .idx, .prf],
   ext .arr `Array.uget .uget [.arr, .idx, .prf],
   ext .arr `Array.set! .set! [.arr, .idx, .val],
   ext .arr `Array.set .set [.arr, .idx, .val, .prf],
   ext .arr `Array.uset .uset [.arr, .idx, .val, .prf],
   ext .arr `Array.push .push [.arr, .val], ext .arr `Array.pop .pop [.arr],
   ext .arr `Array.swap .swap [.arr, .idx, .idx2, .prf, .prf],
   ext .arr `Array.swapIfInBounds .swapIfInBounds [.arr, .idx, .idx2],
   ext .arr `Array.replicate .replicate [.cap, .val],
   ext .arr `Array.mkEmpty .mkEmpty [.cap],
   ext .arr `Array.emptyWithCapacity .mkEmpty [.cap],
   ext .arr `Array.ugetBorrowed .ugetBor [.arr, .idx, .prf],
   ext .arr `Array.getInternalBorrowed .getBor [.arr, .idx, .prf],
   ext .arr `Array.get!InternalBorrowed .getBor! [.dflt, .arr, .idx]] ++
  sarr .floats ++ sarr .bytes ++ (Num.nat :: words).flatMap numRows ++ convRows ++ intRows ++ floatRows ++ strRows ++ refRows ++ linRows

def definitionRows : List Row :=
  [{ name := `Array.append, op := .arr .arr .append, roles := [.ty, .arr, .arr2], forms := .both },
   { name := `Array.reverse, op := .arr .arr .reverse, roles := [.ty, .arr], forms := .both },
   { name := `Array.shrink, op := .arr .arr .shrink, roles := [.ty, .arr, .cap], forms := .both },
   { name := `Array.extract, op := .arr .arr .extract, roles := [.ty, .arr, .idx, .idx2], forms := .both },
   { name := `Array.empty, op := .empty .arr, roles := [.ty] },
   { name := `FloatArray.empty, op := .empty .floats, roles := [] },
   { name := `ByteArray.empty, op := .empty .bytes, roles := [] },
   { name := `Array.setIfInBounds, op := .setIfInBounds .arr, roles := [.ty, .arr, .idx, .val] },
   { name := `Float32.ofNat, op := .conv .nat .f32, roles := [.val] },
   { name := `ST.Prim.Ref.set, op := .ref .set, roles := [.ty, .ty, .ref, .val] }]

def rows : List Row := externRows ++ definitionRows

def Row.key (r : Row) : Name :=
  match r.forms with
  | .redArg => redArg r.name
  | .plain | .both => r.name

def rowTab : Std.HashMap Name (List (Row × Nat)) :=
  rows.zipIdx.foldr (fun e m => m.insert e.1.key (e :: m.getD e.1.key [])) {}

def rowAt? (k f : Name) : Option (Row × Nat) := (rowTab.getD k []).find? (·.1.fires f)

def row? (f : Name) : Option Row :=
  let hit : Option (Row × Nat) := match rowAt? f f, (if base f == f then none else rowAt? (base f) f) with
    | some x, some y => some (if y.2 < x.2 then y else x)
    | x, y => x <|> y
  hit.map (·.1)

def op? (f : Name) : Option PrimOp := (row? f).map (·.op)

def defOp (f : Name) : Option PrimOp := (definitionRows.find? (·.fires f)).map (·.op)

def arrayCopies (copies : List (Name × Name)) (updatesOnly : Bool) : Std.HashMap Name (Name × AOp) :=
  copies.foldl (init := {}) fun m (g, c) => match defOp g with
    | some (.arr .arr op) => if !updatesOnly || op.writes then m.insert g (c, op) else m
    | _ => m

def arg? (f : Name) (k : Role) : Option Nat := (row? f).bind fun r => (r.layout f).idxOf? k

def nameOf? (o : PrimOp) : Option Name := (rows.find? (·.op == o)).map (·.name)

def namesOf (os : List PrimOp) : List Name := os.filterMap nameOf?

def names (p : PrimOp → Bool) : List Name := rows.filterMap fun r => if p r.op then some r.name else none

def table (p : PrimOp → Bool) (k : Row → Option α) : List α := rows.filterMap fun r => if p r.op then k r else none

def emptyOf? (f : Name) : Option Cont :=
  match op? f with
  | some (.arr c .mkEmpty) | some (.empty c) => some c
  | _ => none

def sizeFn? (f : Name) : Option Cont :=
  match op? f with
  | some (.arr c .size) => some c
  | _ => none

def _root_.Hpl.StrOp.fast? : StrOp → Option StrOp
  | .get => some .getFast
  | .next => some .nextFast
  | .byteSize | .length | .getByte | .getFast | .nextFast | .atEnd | .push | .append | .extract => none

def _root_.Hpl.Num.max? : Num → Option Nat
  | .u8 => some (2 ^ 8 - 1) | .u16 => some (2 ^ 16 - 1) | .u32 => some (2 ^ 32 - 1) | .u64 => some (2 ^ 64 - 1)
  | .nat | .usize | .i8 | .i16 | .i32 | .i64 | .isize | .f32 => none

def numOp? (t : Num) (f : Name) : Option NumOp :=
  match op? f with
  | some (.num t' o) => if t' == t then some o else none
  | _ => none

def convOp? (f : Name) : Option (Num × Num) :=
  match op? f with
  | some (.conv s d) => some (s, d)
  | _ => none

def strOp? (f : Name) : Option StrOp :=
  match op? f with
  | some (.str o) => some o
  | _ => none

def refOp? (f : Name) : Option RefOp :=
  match op? f with
  | some (.ref o) => some o
  | _ => none

end Prim

end Hpl
