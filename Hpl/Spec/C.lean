module

public import Hpl.Sem.Interp

public section

section
namespace Hpl.C

inductive Dim where
  | num (n : Nat)
  | closureMaxArgs
  deriving Repr, Inhabited, BEq, Hashable

def Dim.spell : Dim → String
  | .num n => toString n
  | .closureMaxArgs => "LEAN_CLOSURE_MAX_ARGS"

instance : OfNat Dim n := ⟨.num n⟩
instance : Coe Nat Dim := ⟨.num⟩

inductive Ty where
  | bool | u8 | u16 | u32 | u64 | size | int | uint | obj
  | raw (spelling : String)
  | i64 | f32 | f64 | char | void
  | named (n : String)
  | ptr (t : Ty)
  | const (t : Ty)
  | arr (t : Ty)
  | fnPtr (ret : Ty) (params : List Ty)
  | restrict (t : Ty)
  | arrN (t : Ty) (n : Dim)
  | agg (tys : List Ty) (names : List String)
  | uni (tys : List Ty) (names : List String)
  | atomic (t : Ty)
  deriving Inhabited

mutual
def Ty.spell : Ty → String
  | .bool => "bool" | .u8 => "uint8_t" | .u16 => "uint16_t" | .u32 => "uint32_t" | .u64 => "uint64_t" | .size => "size_t"
  | .int => "int" | .uint => "unsigned" | .obj => "lean_object*" | .raw s => s
  | .i64 => "int64_t" | .f32 => "float" | .f64 => "double" | .char => "char" | .void => "void" | .named n => n
  | .ptr t => t.spell ++ "*" | .arr t => t.spell ++ "[]"
  | .const t => match t with
    | .ptr _ => t.spell ++ " const"
    | _ => "const " ++ t.spell
  | .fnPtr r ps => r.spell ++ " (*)(" ++ Ty.spells ps ++ ")"
  | .restrict t => t.spell ++ " restrict"
  | .arrN t n => t.spell ++ "[" ++ n.spell ++ "]"
  | .agg ts xs => "struct { " ++ Ty.fields ts xs ++ "}"
  | .uni ts xs => "union { " ++ Ty.fields ts xs ++ "}"
  | .atomic t => "_Atomic " ++ t.spell
termination_by structural t => t
def Ty.spells : List Ty → String
  | [] => ""
  | [t] => t.spell
  | t :: ts => t.spell ++ ", " ++ Ty.spells ts
termination_by structural ts => ts
def Ty.fields : List Ty → List String → String
  | .arrN t n :: ts, x :: xs => t.spell ++ " " ++ x ++ "[" ++ n.spell ++ "]; " ++ Ty.fields ts xs
  | .fnPtr r ps :: ts, x :: xs => r.spell ++ " (*" ++ x ++ ")(" ++ Ty.spells ps ++ "); " ++ Ty.fields ts xs
  | t :: ts, x :: xs => t.spell ++ " " ++ x ++ "; " ++ Ty.fields ts xs
  | [], _ | _ :: _, [] => ""
termination_by structural ts _ => ts
end

def Ty.declare : Ty → String → String
  | .arrN t n, x => t.declare (x ++ "[" ++ n.spell ++ "]")
  | .fnPtr r ps, x => r.spell ++ " (*" ++ x ++ ")(" ++ Ty.spells ps ++ ")"
  | t@(.bool), x | t@(.u8), x | t@(.u16), x | t@(.u32), x | t@(.u64), x | t@(.size), x | t@(.int), x | t@(.uint), x | t@(.obj), x
  | t@(.raw _), x | t@(.i64), x | t@(.f32), x | t@(.f64), x | t@(.char), x | t@(.void), x | t@(.named _), x | t@(.ptr _), x
  | t@(.const _), x | t@(.arr _), x | t@(.restrict _), x | t@(.agg ..), x | t@(.uni ..), x | t@(.atomic _), x => t.spell ++ " " ++ x

mutual
def Ty.beq : Ty → Ty → Bool
  | .bool, .bool => true
  | .u8, .u8 => true
  | .u16, .u16 => true
  | .u32, .u32 => true
  | .u64, .u64 => true
  | .size, .size => true
  | .int, .int => true
  | .uint, .uint => true
  | .obj, .obj => true
  | .raw s0a, .raw s0b => s0a == s0b
  | .i64, .i64 => true
  | .f32, .f32 => true
  | .f64, .f64 => true
  | .char, .char => true
  | .void, .void => true
  | .named s0a, .named s0b => s0a == s0b
  | .ptr t0a, .ptr t0b => Ty.beq t0a t0b
  | .const t0a, .const t0b => Ty.beq t0a t0b
  | .arr t0a, .arr t0b => Ty.beq t0a t0b
  | .fnPtr t0a ts1a, .fnPtr t0b ts1b => Ty.beq t0a t0b && Ty.beqs ts1a ts1b
  | .restrict t0a, .restrict t0b => Ty.beq t0a t0b
  | .arrN t0a n1a, .arrN t0b n1b => Ty.beq t0a t0b && n1a == n1b
  | .agg ts0a xs1a, .agg ts0b xs1b => Ty.beqs ts0a ts0b && xs1a == xs1b
  | .uni ts0a xs1a, .uni ts0b xs1b => Ty.beqs ts0a ts0b && xs1a == xs1b
  | .atomic t0a, .atomic t0b => Ty.beq t0a t0b
  | .bool, _ | .u8, _ | .u16, _ | .u32, _ | .u64, _ | .size, _ | .int, _ | .uint, _ | .obj, _ | .raw .., _ | .i64, _ | .f32, _ | .f64, _ | .char, _ | .void, _ | .named .., _ | .ptr .., _ | .const .., _ | .arr .., _ | .fnPtr .., _ | .restrict .., _ | .arrN .., _ | .agg .., _ | .uni .., _ | .atomic .., _ => false
def Ty.beqs : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqs as bs
  | [], _ :: _ | _ :: _, [] => false
end

instance : BEq Ty := ⟨Ty.beq⟩

mutual
def Ty.hashOf : Ty → UInt64
  | .bool => 0
  | .u8 => 1
  | .u16 => 2
  | .u32 => 3
  | .u64 => 4
  | .size => 5
  | .int => 6
  | .uint => 7
  | .obj => 8
  | .raw s0 => mixHash (9) (hash s0)
  | .i64 => 10
  | .f32 => 11
  | .f64 => 12
  | .char => 13
  | .void => 14
  | .named s0 => mixHash (15) (hash s0)
  | .ptr t0 => mixHash (16) (Ty.hashOf t0)
  | .const t0 => mixHash (17) (Ty.hashOf t0)
  | .arr t0 => mixHash (18) (Ty.hashOf t0)
  | .fnPtr t0 ts1 => mixHash (mixHash (19) (Ty.hashOf t0)) (Ty.hashAll 7 ts1)
  | .restrict t0 => mixHash (20) (Ty.hashOf t0)
  | .arrN t0 n1 => mixHash (mixHash (21) (Ty.hashOf t0)) (hash n1)
  | .agg ts0 xs1 => mixHash (mixHash (22) (Ty.hashAll 7 ts0)) (hash xs1)
  | .uni ts0 xs1 => mixHash (mixHash (23) (Ty.hashAll 7 ts0)) (hash xs1)
  | .atomic t0 => mixHash (24) (Ty.hashOf t0)
def Ty.hashAll (r : UInt64) : List Ty → UInt64
  | [] => r
  | t :: ts => Ty.hashAll (mixHash r (Ty.hashOf t)) ts
end

instance : Hashable Ty := ⟨Ty.hashOf⟩

mutual
def Ty.reprAt : Ty → Nat → Std.Format
  | .bool, p => reprCtor "Hpl.C.Ty.bool" [] p
  | .u8, p => reprCtor "Hpl.C.Ty.u8" [] p
  | .u16, p => reprCtor "Hpl.C.Ty.u16" [] p
  | .u32, p => reprCtor "Hpl.C.Ty.u32" [] p
  | .u64, p => reprCtor "Hpl.C.Ty.u64" [] p
  | .size, p => reprCtor "Hpl.C.Ty.size" [] p
  | .int, p => reprCtor "Hpl.C.Ty.int" [] p
  | .uint, p => reprCtor "Hpl.C.Ty.uint" [] p
  | .obj, p => reprCtor "Hpl.C.Ty.obj" [] p
  | .raw s0, p => reprCtor "Hpl.C.Ty.raw" [reprArg s0] p
  | .i64, p => reprCtor "Hpl.C.Ty.i64" [] p
  | .f32, p => reprCtor "Hpl.C.Ty.f32" [] p
  | .f64, p => reprCtor "Hpl.C.Ty.f64" [] p
  | .char, p => reprCtor "Hpl.C.Ty.char" [] p
  | .void, p => reprCtor "Hpl.C.Ty.void" [] p
  | .named s0, p => reprCtor "Hpl.C.Ty.named" [reprArg s0] p
  | .ptr t0, p => reprCtor "Hpl.C.Ty.ptr" [Ty.reprAt t0 max_prec] p
  | .const t0, p => reprCtor "Hpl.C.Ty.const" [Ty.reprAt t0 max_prec] p
  | .arr t0, p => reprCtor "Hpl.C.Ty.arr" [Ty.reprAt t0 max_prec] p
  | .fnPtr t0 ts1, p => reprCtor "Hpl.C.Ty.fnPtr" [Ty.reprAt t0 max_prec, reprList (Ty.reprAll ts1)] p
  | .restrict t0, p => reprCtor "Hpl.C.Ty.restrict" [Ty.reprAt t0 max_prec] p
  | .arrN t0 n1, p => reprCtor "Hpl.C.Ty.arrN" [Ty.reprAt t0 max_prec, reprArg n1] p
  | .agg ts0 xs1, p => reprCtor "Hpl.C.Ty.agg" [reprList (Ty.reprAll ts0), reprArg xs1] p
  | .uni ts0 xs1, p => reprCtor "Hpl.C.Ty.uni" [reprList (Ty.reprAll ts0), reprArg xs1] p
  | .atomic t0, p => reprCtor "Hpl.C.Ty.atomic" [Ty.reprAt t0 max_prec] p
def Ty.reprAll : List Ty → List Std.Format
  | [] => []
  | t :: ts => Ty.reprAt t 0 :: Ty.reprAll ts
end

instance : Repr Ty := ⟨Ty.reprAt⟩

inductive Lit where
  | dec (n : Nat)
  | decU (n : Nat)
  | u64 (n : Nat)
  deriving BEq, Repr, Inhabited, Hashable

inductive BinOp where
  | add | sub | mul | div | mod | shl | shr | lt | le | gt | ge | eq | ne | band | bor | bxor | land | lor
  deriving BEq, Repr, Inhabited, Hashable

def BinOp.spell : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .shl => "<<" | .shr => ">>"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!=" | .band => "&" | .bor => "|" | .bxor => "^"
  | .land => "&&" | .lor => "||"

inductive Rd where
  | box | unbox | isScalar
  | unsignedToNat
  | objTag | ptrTag
  | ctorGet | ctorGetUsize | ctorGetScalar (t : Ty)
  | unboxWord (t : Ty)
  deriving BEq, Repr, Inhabited, Hashable

def Ty.suffix : Ty → String
  | .u16 => "uint16" | .u32 => "uint32" | .u64 => "uint64" | .size => "usize" | _ => "uint8"

def Rd.spell : Rd → String
  | .box => "lean_box" | .unbox => "lean_unbox" | .isScalar => "lean_is_scalar" | .unsignedToNat => "lean_unsigned_to_nat" | .objTag => "lean_obj_tag" | .ptrTag => "lean_ptr_tag"
  | .ctorGet => "lean_ctor_get" | .ctorGetUsize => "lean_ctor_get_usize" | .ctorGetScalar t => s!"lean_ctor_get_{t.suffix}"
  | .unboxWord t => s!"lean_unbox_{t.suffix}"

inductive Expr where
  | var (x : String)
  | lit (l : Lit)
  | sizeof (t : String)
  | paren (e : Expr)
  | cast (t : Ty) (e : Expr)
  | bin (op : BinOp) (a b : Expr)
  | tbin (op : BinOp) (a b : Expr)
  | not (e : Expr)
  | cond (c a b : Expr)
  | rd (f : Rd) (args : List Expr)
  | unreachableIf (c e : Expr)
  | raw (text : String)
  | call (f : Expr) (args : List Expr)
  | str (s : String)
  | member (e : Expr) (m : String)
  | arrow (e : Expr) (m : String)
  | index (a i : Expr)
  | addr (e : Expr)
  | deref (e : Expr)
  | compl (e : Expr)
  | braces (es : List Expr)
  | desig (field : String) (e : Expr)
  | pat (pattern : String) (args : List Expr)
  | neg (e : Expr)
  deriving Inhabited

mutual
def Expr.beq : Expr → Expr → Bool
  | .var v0a, .var v0b => v0a == v0b
  | .lit v0a, .lit v0b => v0a == v0b
  | .sizeof v0a, .sizeof v0b => v0a == v0b
  | .paren e0a, .paren e0b => Expr.beq e0a e0b
  | .cast v0a e1a, .cast v0b e1b => v0a == v0b && Expr.beq e1a e1b
  | .bin v0a e1a e2a, .bin v0b e1b e2b => v0a == v0b && Expr.beq e1a e1b && Expr.beq e2a e2b
  | .tbin v0a e1a e2a, .tbin v0b e1b e2b => v0a == v0b && Expr.beq e1a e1b && Expr.beq e2a e2b
  | .not e0a, .not e0b => Expr.beq e0a e0b
  | .cond e0a e1a e2a, .cond e0b e1b e2b => Expr.beq e0a e0b && Expr.beq e1a e1b && Expr.beq e2a e2b
  | .rd v0a es1a, .rd v0b es1b => v0a == v0b && Expr.beqs es1a es1b
  | .unreachableIf e0a e1a, .unreachableIf e0b e1b => Expr.beq e0a e0b && Expr.beq e1a e1b
  | .raw v0a, .raw v0b => v0a == v0b
  | .call e0a es1a, .call e0b es1b => Expr.beq e0a e0b && Expr.beqs es1a es1b
  | .str v0a, .str v0b => v0a == v0b
  | .member e0a v1a, .member e0b v1b => Expr.beq e0a e0b && v1a == v1b
  | .arrow e0a v1a, .arrow e0b v1b => Expr.beq e0a e0b && v1a == v1b
  | .index e0a e1a, .index e0b e1b => Expr.beq e0a e0b && Expr.beq e1a e1b
  | .addr e0a, .addr e0b => Expr.beq e0a e0b
  | .deref e0a, .deref e0b => Expr.beq e0a e0b
  | .compl e0a, .compl e0b => Expr.beq e0a e0b
  | .braces es0a, .braces es0b => Expr.beqs es0a es0b
  | .desig v0a e1a, .desig v0b e1b => v0a == v0b && Expr.beq e1a e1b
  | .pat v0a es1a, .pat v0b es1b => v0a == v0b && Expr.beqs es1a es1b
  | .neg e0a, .neg e0b => Expr.beq e0a e0b
  | .var .., _ | .lit .., _ | .sizeof .., _ | .paren .., _ | .cast .., _ | .bin .., _ | .tbin .., _ | .not .., _ | .cond .., _ | .rd .., _ | .unreachableIf .., _ | .raw .., _ | .call .., _ | .str .., _ | .member .., _ | .arrow .., _ | .index .., _ | .addr .., _ | .deref .., _ | .compl .., _ | .braces .., _ | .desig .., _ | .pat .., _ | .neg .., _ => false
def Expr.beqs : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => Expr.beq a b && Expr.beqs as bs
  | [], _ :: _ | _ :: _, [] => false
end

instance : BEq Expr := ⟨Expr.beq⟩

mutual
def Expr.hashOf : Expr → UInt64
  | .var v0 => mixHash (0) (hash v0)
  | .lit v0 => mixHash (1) (hash v0)
  | .sizeof v0 => mixHash (2) (hash v0)
  | .paren e0 => mixHash (3) (Expr.hashOf e0)
  | .cast v0 e1 => mixHash (mixHash (4) (hash v0)) (Expr.hashOf e1)
  | .bin v0 e1 e2 => mixHash (mixHash (mixHash (5) (hash v0)) (Expr.hashOf e1)) (Expr.hashOf e2)
  | .tbin v0 e1 e2 => mixHash (mixHash (mixHash (6) (hash v0)) (Expr.hashOf e1)) (Expr.hashOf e2)
  | .not e0 => mixHash (7) (Expr.hashOf e0)
  | .cond e0 e1 e2 => mixHash (mixHash (mixHash (8) (Expr.hashOf e0)) (Expr.hashOf e1)) (Expr.hashOf e2)
  | .rd v0 es1 => mixHash (mixHash (9) (hash v0)) (Expr.hashAll 7 es1)
  | .unreachableIf e0 e1 => mixHash (mixHash (10) (Expr.hashOf e0)) (Expr.hashOf e1)
  | .raw v0 => mixHash (11) (hash v0)
  | .call e0 es1 => mixHash (mixHash (12) (Expr.hashOf e0)) (Expr.hashAll 7 es1)
  | .str v0 => mixHash (13) (hash v0)
  | .member e0 v1 => mixHash (mixHash (14) (Expr.hashOf e0)) (hash v1)
  | .arrow e0 v1 => mixHash (mixHash (15) (Expr.hashOf e0)) (hash v1)
  | .index e0 e1 => mixHash (mixHash (16) (Expr.hashOf e0)) (Expr.hashOf e1)
  | .addr e0 => mixHash (17) (Expr.hashOf e0)
  | .deref e0 => mixHash (18) (Expr.hashOf e0)
  | .compl e0 => mixHash (19) (Expr.hashOf e0)
  | .braces es0 => mixHash (20) (Expr.hashAll 7 es0)
  | .desig v0 e1 => mixHash (mixHash (21) (hash v0)) (Expr.hashOf e1)
  | .pat v0 es1 => mixHash (mixHash (22) (hash v0)) (Expr.hashAll 7 es1)
  | .neg e0 => mixHash (23) (Expr.hashOf e0)
def Expr.hashAll (r : UInt64) : List Expr → UInt64
  | [] => r
  | e :: es => Expr.hashAll (mixHash r (Expr.hashOf e)) es
end

instance : Hashable Expr := ⟨Expr.hashOf⟩

mutual
def Expr.reprAt : Expr → Nat → Std.Format
  | .var v0, p => reprCtor "Hpl.C.Expr.var" [reprArg v0] p
  | .lit v0, p => reprCtor "Hpl.C.Expr.lit" [reprArg v0] p
  | .sizeof v0, p => reprCtor "Hpl.C.Expr.sizeof" [reprArg v0] p
  | .paren e0, p => reprCtor "Hpl.C.Expr.paren" [Expr.reprAt e0 max_prec] p
  | .cast v0 e1, p => reprCtor "Hpl.C.Expr.cast" [reprArg v0, Expr.reprAt e1 max_prec] p
  | .bin v0 e1 e2, p => reprCtor "Hpl.C.Expr.bin" [reprArg v0, Expr.reprAt e1 max_prec, Expr.reprAt e2 max_prec] p
  | .tbin v0 e1 e2, p => reprCtor "Hpl.C.Expr.tbin" [reprArg v0, Expr.reprAt e1 max_prec, Expr.reprAt e2 max_prec] p
  | .not e0, p => reprCtor "Hpl.C.Expr.not" [Expr.reprAt e0 max_prec] p
  | .cond e0 e1 e2, p => reprCtor "Hpl.C.Expr.cond" [Expr.reprAt e0 max_prec, Expr.reprAt e1 max_prec, Expr.reprAt e2 max_prec] p
  | .rd v0 es1, p => reprCtor "Hpl.C.Expr.rd" [reprArg v0, reprList (Expr.reprAll es1)] p
  | .unreachableIf e0 e1, p => reprCtor "Hpl.C.Expr.unreachableIf" [Expr.reprAt e0 max_prec, Expr.reprAt e1 max_prec] p
  | .raw v0, p => reprCtor "Hpl.C.Expr.raw" [reprArg v0] p
  | .call e0 es1, p => reprCtor "Hpl.C.Expr.call" [Expr.reprAt e0 max_prec, reprList (Expr.reprAll es1)] p
  | .str v0, p => reprCtor "Hpl.C.Expr.str" [reprArg v0] p
  | .member e0 v1, p => reprCtor "Hpl.C.Expr.member" [Expr.reprAt e0 max_prec, reprArg v1] p
  | .arrow e0 v1, p => reprCtor "Hpl.C.Expr.arrow" [Expr.reprAt e0 max_prec, reprArg v1] p
  | .index e0 e1, p => reprCtor "Hpl.C.Expr.index" [Expr.reprAt e0 max_prec, Expr.reprAt e1 max_prec] p
  | .addr e0, p => reprCtor "Hpl.C.Expr.addr" [Expr.reprAt e0 max_prec] p
  | .deref e0, p => reprCtor "Hpl.C.Expr.deref" [Expr.reprAt e0 max_prec] p
  | .compl e0, p => reprCtor "Hpl.C.Expr.compl" [Expr.reprAt e0 max_prec] p
  | .braces es0, p => reprCtor "Hpl.C.Expr.braces" [reprList (Expr.reprAll es0)] p
  | .desig v0 e1, p => reprCtor "Hpl.C.Expr.desig" [reprArg v0, Expr.reprAt e1 max_prec] p
  | .pat v0 es1, p => reprCtor "Hpl.C.Expr.pat" [reprArg v0, reprList (Expr.reprAll es1)] p
  | .neg e0, p => reprCtor "Hpl.C.Expr.neg" [Expr.reprAt e0 max_prec] p
def Expr.reprAll : List Expr → List Std.Format
  | [] => []
  | e :: es => Expr.reprAt e 0 :: Expr.reprAll es
end

instance : Repr Expr := ⟨Expr.reprAt⟩

inductive Fx where
  | allocCtor
  | ctorSet | ctorSetUsize | ctorSetScalar (t : Ty)
  | boxWord (t : Ty)
  | inc | incN | incRef | incRefN | dec | decRef
  | unreachable
  deriving BEq, Repr, Inhabited, Hashable

def Fx.spell : Fx → String
  | .allocCtor => "lean_alloc_ctor" | .ctorSet => "lean_ctor_set" | .ctorSetUsize => "lean_ctor_set_usize"
  | .ctorSetScalar t => s!"lean_ctor_set_{t.suffix}" | .boxWord t => s!"lean_box_{t.suffix}"
  | .inc => "lean_inc" | .incN => "lean_inc_n" | .incRef => "lean_inc_ref" | .incRefN => "lean_inc_ref_n" | .dec => "hpl_dec"
  | .decRef => "hpl_dec_ref" | .unreachable => "lean_internal_panic_unreachable"

inductive Callee where
  | fn (sym : String)
  | ext (sym : String) (lean : Lean.Name)
  | fx (f : Fx)
  | c (f : Expr)
  deriving BEq, Repr, Inhabited, Hashable

inductive Stmt where
  | assign (x : String) (e : Expr)
  | decl (t : Ty) (x : String) (e : Expr)
  | call (x : Option String) (f : Callee) (args : List Expr)
  | block (ss : List Stmt)
  | switch (e : Expr) (arms : List (Option Nat × Stmt))
  | label (l : String)
  | goto (l : String)
  | ret (e : Expr)
  | retCall (musttail : Bool) (f : Callee) (args : List Expr)
  | unreachableIf (c : Expr)
  | expr (e : Expr)
  | set (lhs e : Expr)
  | when (c : Expr) (t : Stmt)
  | ite (c : Expr) (t e : Stmt)
  | retVoid
  | cont
  | brk
  | loop (unroll : Bool) (body : List Stmt)
  | staticAssert (e : Expr) (msg : String)
  | forLoop (init : List Stmt) (c : Expr) (step : List Stmt) (body : Stmt)
  deriving Inhabited

mutual
def Stmt.reprAt : Stmt → Nat → Std.Format
  | .assign v0 v1, p => reprCtor "Hpl.C.Stmt.assign" [reprArg v0, reprArg v1] p
  | .decl v0 v1 v2, p => reprCtor "Hpl.C.Stmt.decl" [reprArg v0, reprArg v1, reprArg v2] p
  | .call v0 v1 v2, p => reprCtor "Hpl.C.Stmt.call" [reprArg v0, reprArg v1, reprArg v2] p
  | .block ss0, p => reprCtor "Hpl.C.Stmt.block" [reprList (Stmt.reprAll ss0)] p
  | .switch v0 arms1, p => reprCtor "Hpl.C.Stmt.switch" [reprArg v0, reprList (Stmt.reprArms arms1)] p
  | .label v0, p => reprCtor "Hpl.C.Stmt.label" [reprArg v0] p
  | .goto v0, p => reprCtor "Hpl.C.Stmt.goto" [reprArg v0] p
  | .ret v0, p => reprCtor "Hpl.C.Stmt.ret" [reprArg v0] p
  | .retCall v0 v1 v2, p => reprCtor "Hpl.C.Stmt.retCall" [reprArg v0, reprArg v1, reprArg v2] p
  | .unreachableIf v0, p => reprCtor "Hpl.C.Stmt.unreachableIf" [reprArg v0] p
  | .expr v0, p => reprCtor "Hpl.C.Stmt.expr" [reprArg v0] p
  | .set v0 v1, p => reprCtor "Hpl.C.Stmt.set" [reprArg v0, reprArg v1] p
  | .when v0 s1, p => reprCtor "Hpl.C.Stmt.when" [reprArg v0, Stmt.reprAt s1 max_prec] p
  | .ite v0 s1 s2, p => reprCtor "Hpl.C.Stmt.ite" [reprArg v0, Stmt.reprAt s1 max_prec, Stmt.reprAt s2 max_prec] p
  | .retVoid, p => reprCtor "Hpl.C.Stmt.retVoid" [] p
  | .cont, p => reprCtor "Hpl.C.Stmt.cont" [] p
  | .brk, p => reprCtor "Hpl.C.Stmt.brk" [] p
  | .loop v0 ss1, p => reprCtor "Hpl.C.Stmt.loop" [reprArg v0, reprList (Stmt.reprAll ss1)] p
  | .staticAssert v0 v1, p => reprCtor "Hpl.C.Stmt.staticAssert" [reprArg v0, reprArg v1] p
  | .forLoop ss0 v1 ss2 s3, p => reprCtor "Hpl.C.Stmt.forLoop" [reprList (Stmt.reprAll ss0), reprArg v1, reprList (Stmt.reprAll ss2), Stmt.reprAt s3 max_prec] p
def Stmt.reprAll : List Stmt → List Std.Format
  | [] => []
  | s :: ss => Stmt.reprAt s 0 :: Stmt.reprAll ss
def Stmt.reprArms : List (Option Nat × Stmt) → List Std.Format
  | [] => []
  | (n, s) :: as => reprPair (repr n) (Stmt.reprAt s 0) :: Stmt.reprArms as
end

instance : Repr Stmt := ⟨Stmt.reprAt⟩

mutual
def Stmt.beq : Stmt → Stmt → Bool
  | .assign v0a v1a, .assign v0b v1b => v0a == v0b && v1a == v1b
  | .decl v0a v1a v2a, .decl v0b v1b v2b => v0a == v0b && v1a == v1b && v2a == v2b
  | .call v0a v1a v2a, .call v0b v1b v2b => v0a == v0b && v1a == v1b && v2a == v2b
  | .block ss0a, .block ss0b => Stmt.beqs ss0a ss0b
  | .switch v0a arms1a, .switch v0b arms1b => v0a == v0b && Stmt.beqArms arms1a arms1b
  | .label v0a, .label v0b => v0a == v0b
  | .goto v0a, .goto v0b => v0a == v0b
  | .ret v0a, .ret v0b => v0a == v0b
  | .retCall v0a v1a v2a, .retCall v0b v1b v2b => v0a == v0b && v1a == v1b && v2a == v2b
  | .unreachableIf v0a, .unreachableIf v0b => v0a == v0b
  | .expr v0a, .expr v0b => v0a == v0b
  | .set v0a v1a, .set v0b v1b => v0a == v0b && v1a == v1b
  | .when v0a s1a, .when v0b s1b => v0a == v0b && Stmt.beq s1a s1b
  | .ite v0a s1a s2a, .ite v0b s1b s2b => v0a == v0b && Stmt.beq s1a s1b && Stmt.beq s2a s2b
  | .retVoid, .retVoid | .cont, .cont | .brk, .brk => true
  | .loop v0a ss1a, .loop v0b ss1b => v0a == v0b && Stmt.beqs ss1a ss1b
  | .staticAssert v0a v1a, .staticAssert v0b v1b => v0a == v0b && v1a == v1b
  | .forLoop ss0a v1a ss2a s3a, .forLoop ss0b v1b ss2b s3b => Stmt.beqs ss0a ss0b && v1a == v1b && Stmt.beqs ss2a ss2b && Stmt.beq s3a s3b
  | .assign .., _ | .decl .., _ | .call .., _ | .block .., _ | .switch .., _ | .label .., _ | .goto .., _ | .ret .., _ | .retCall .., _ | .unreachableIf .., _ | .expr .., _ | .set .., _ | .when .., _ | .ite .., _ | .retVoid, _ | .cont, _ | .brk, _ | .loop .., _ | .staticAssert .., _ | .forLoop .., _ => false
def Stmt.beqs : List Stmt → List Stmt → Bool
  | [], [] => true
  | a :: as, b :: bs => Stmt.beq a b && Stmt.beqs as bs
  | [], _ :: _ | _ :: _, [] => false
def Stmt.beqArms : List (Option Nat × Stmt) → List (Option Nat × Stmt) → Bool
  | [], [] => true
  | (na, a) :: as, (nb, b) :: bs => na == nb && Stmt.beq a b && Stmt.beqArms as bs
  | [], _ :: _ | _ :: _, [] => false
end

instance : BEq Stmt := ⟨Stmt.beq⟩

mutual
def Stmt.hashOf : Stmt → UInt64
  | .assign v0 v1 => mixHash (mixHash (0) (hash v0)) (hash v1)
  | .decl v0 v1 v2 => mixHash (mixHash (mixHash (1) (hash v0)) (hash v1)) (hash v2)
  | .call v0 v1 v2 => mixHash (mixHash (mixHash (2) (hash v0)) (hash v1)) (hash v2)
  | .block ss0 => mixHash (3) (Stmt.hashAll 7 ss0)
  | .switch v0 arms1 => mixHash (mixHash (4) (hash v0)) (Stmt.hashArms 7 arms1)
  | .label v0 => mixHash (5) (hash v0)
  | .goto v0 => mixHash (6) (hash v0)
  | .ret v0 => mixHash (7) (hash v0)
  | .retCall v0 v1 v2 => mixHash (mixHash (mixHash (8) (hash v0)) (hash v1)) (hash v2)
  | .unreachableIf v0 => mixHash (9) (hash v0)
  | .expr v0 => mixHash (10) (hash v0)
  | .set v0 v1 => mixHash (mixHash (11) (hash v0)) (hash v1)
  | .when v0 s1 => mixHash (mixHash (12) (hash v0)) (Stmt.hashOf s1)
  | .ite v0 s1 s2 => mixHash (mixHash (mixHash (13) (hash v0)) (Stmt.hashOf s1)) (Stmt.hashOf s2)
  | .retVoid => 14
  | .cont => 15
  | .brk => 16
  | .loop v0 ss1 => mixHash (mixHash (17) (hash v0)) (Stmt.hashAll 7 ss1)
  | .staticAssert v0 v1 => mixHash (mixHash (18) (hash v0)) (hash v1)
  | .forLoop ss0 v1 ss2 s3 => mixHash (mixHash (mixHash (Stmt.hashAll 19 ss0) (hash v1)) (Stmt.hashAll 7 ss2)) (Stmt.hashOf s3)
def Stmt.hashAll (r : UInt64) : List Stmt → UInt64
  | [] => r
  | s :: ss => Stmt.hashAll (mixHash r (Stmt.hashOf s)) ss
def Stmt.hashArms (r : UInt64) : List (Option Nat × Stmt) → UInt64
  | [] => r
  | (n, s) :: as => Stmt.hashArms (mixHash (mixHash r (hash n)) (Stmt.hashOf s)) as
end

instance : Hashable Stmt := ⟨Stmt.hashOf⟩

inductive Scope where
  | plain | leanExport | static | hidden | extern
  deriving BEq, Repr, Inhabited, Hashable

inductive Inl where
  | plain | hint | always
  deriving BEq, Repr, Inhabited, Hashable

inductive Attr where
  | cold
  | tls
  | used
  | weak
  | noinline
  | rtHot
  | rtAlways
  | leanMalloc
  | tkWeak
  | musttail
  | tlsInitialExec
  | tlsLocalExec
  | tailCall
  | tlsIe
  | tlsLe
  | noreturn
  | destructor
  | aligned (bytes : Nat)
  | leanAlways
  | alias (target : String)
  deriving BEq, Repr, Inhabited, Hashable

structure Link where
  scope : Scope
  inl : Inl := .plain
  attrs : List Attr := []
  deriving BEq, Repr, Inhabited, Hashable

structure Fn where
  link : Link
  ret : Ty
  sym : String
  params : List (Ty × String)
  locals : List (Ty × String)
  body : List Stmt
  src : Option (String × Nat) := none
  deriving Repr, Inhabited, BEq, Hashable

inductive Item where
  | fn (f : Fn)
  | proto (link : Link) (ret : Ty) (sym : String) (params : List (Ty × String))
  | global (link : Link) (t : Ty) (sym : String) (init : Option Expr)
  | staticAssert (e : Expr) (msg : String)
  deriving Repr, Inhabited, BEq, Hashable

def Ty.raws : Ty → List String
  | .raw s => [s]
  | .bool | .u8 | .u16 | .u32 | .u64 | .size | .int | .uint | .obj => []
  | t@.i64 | t@.f32 | t@.f64 | t@.char | t@.void | t@(.named _) | t@(.ptr _) | t@(.const _) | t@(.arr _) | t@(.fnPtr ..) | t@(.restrict _) | t@(.arrN ..) | t@(.agg ..) | t@(.uni ..) | t@(.atomic _) => [t.spell]
mutual
def Expr.raws : Expr → List String
  | .var _ | .lit _ | .sizeof _ => []
  | .paren e | .not e => e.raws
  | .cast t e => t.raws ++ e.raws
  | .bin _ a b | .tbin _ a b | .unreachableIf a b => a.raws ++ b.raws
  | .cond c a b => c.raws ++ a.raws ++ b.raws
  | .rd _ as => Expr.rawsList as
  | .raw t => [t]
  | .call (.var f) as => f :: Expr.rawsList as
  | .call f as => "()" :: f.raws ++ Expr.rawsList as
  | .str s => [s]
  | .member e m | .arrow e m | .desig m e => m :: e.raws
  | .index a i => "[]" :: a.raws ++ i.raws
  | .addr e => "&" :: e.raws
  | .deref e => "*" :: e.raws
  | .compl e => "~" :: e.raws
  | .neg e => "-" :: e.raws
  | .braces es => "{}" :: Expr.rawsList es
  | .pat p as => p :: Expr.rawsList as
def Expr.rawsList : List Expr → List String
  | [] => []
  | e :: es => e.raws ++ Expr.rawsList es
end
def Callee.raws : Callee → List String
  | .c (.var f) => [f]
  | .c f => "()" :: f.raws
  | .fn _ | .ext .. | .fx _ => []
mutual
def Stmt.raws : Stmt → List String
  | .assign _ e | .ret e | .unreachableIf e => e.raws
  | .decl t _ e => t.raws ++ e.raws
  | .call _ c as | .retCall _ c as => c.raws ++ Expr.rawsList as
  | .block ss | .loop _ ss => Stmt.rawsList ss
  | .switch e arms => e.raws ++ Stmt.rawsArms arms
  | .label _ | .goto _ => []
  | .expr e => ";" :: e.raws
  | .set l e => "=" :: l.raws ++ e.raws
  | .when c t => "if" :: c.raws ++ t.raws
  | .ite c t e => "if" :: c.raws ++ t.raws ++ e.raws
  | .retVoid => ["return"]
  | .cont => []
  | .brk => ["break"]
  | .staticAssert e _ => "_Static_assert" :: e.raws
  | .forLoop i c st b => Stmt.rawsList i ++ c.raws ++ Stmt.rawsList st ++ b.raws
def Stmt.rawsList : List Stmt → List String
  | [] => []
  | s :: ss => s.raws ++ Stmt.rawsList ss
def Stmt.rawsArms : List (Option Nat × Stmt) → List String
  | [] => []
  | (_, s) :: as => s.raws ++ Stmt.rawsArms as
end
def Fn.raws (f : Fn) : List String :=
  f.ret.raws ++ (f.params ++ f.locals).flatMap (·.1.raws) ++ Stmt.rawsList f.body

def Ty.modelled (t : Ty) : Bool := t.raws.isEmpty

mutual
def Stmt.calls : Stmt → List String
  | .call _ (.fn s) _ | .retCall _ (.fn s) _ => [s]
  | .block ss | .loop _ ss => Stmt.callsList ss
  | .switch _ arms => Stmt.callsArms arms
  | .forLoop i _ st b => Stmt.callsList i ++ Stmt.callsList st ++ b.calls
  | _ => []

def Stmt.callsList : List Stmt → List String
  | [] => []
  | s :: ss => s.calls ++ Stmt.callsList ss

def Stmt.callsArms : List (Option Nat × Stmt) → List String
  | [] => []
  | (_, s) :: as => s.calls ++ Stmt.callsArms as
end

def Fn.modelled (f : Fn) : Bool := f.raws.isEmpty

end Hpl.C
end

section
namespace Hpl.C
open Hpl.Interp (Val Obj Cell OV)

inductive Err where
  | ub (what : String)
  | unmodelled (what : String)
  | refused (what : String)
  | abort (what : String)
  | fuel
  deriving Inhabited, Repr, BEq

def Ty.bits : Ty → Option Nat
  | .bool => some 1 | .u8 => some 8 | .u16 => some 16 | .u32 | .uint | .int => some 32 | .u64 | .size => some 64
  | _ => none

def Ty.signed : Ty → Bool
  | .int => true
  | _ => false

def Ty.bytes : Ty → Nat
  | .bool | .u8 => 1 | .u16 => 2 | .u32 | .uint | .int => 4
  | _ => 8

def Ty.canon : Ty → Ty
  | .u32 => .uint
  | .u64 => .size
  | t => t

def Ty.promote : Ty → Ty
  | .bool | .u8 | .u16 => .int
  | t => t.canon

def common (a b : Ty) : Ty :=
  let a := a.promote
  let b := b.promote
  if a == .size || b == .size then .size else if a == .uint || b == .uint then .uint else .int

def wrap (t : Ty) (n : Int) : Int :=
  match t with
  | .bool => if n == 0 then 0 else 1
  | .int => let m := n % 2 ^ 32; if m ≥ 2 ^ 31 then m - 2 ^ 32 else m
  | t => n % 2 ^ t.bits.getD 64

def inRange (t : Ty) (n : Int) : Bool := wrap t n == n

inductive V where
  | num (t : Ty) (n : Int)
  | obj (v : Val)
  deriving Inhabited

def conv (t : Ty) : V → Except Err V
  | .num _ n => if t.bits.isSome then .ok (.num t (wrap t n)) else .error (.unmodelled s!"an integer converted to {t.spell}")
  | .obj v => if t == .obj then .ok (.obj v) else .error (.unmodelled s!"a lean_object* converted to {t.spell}")

def num : V → Except Err Int
  | .num _ n => .ok n
  | .obj _ => .error (.unmodelled "a lean_object* used as a number")

def Lit.ty : Lit → Except Err Ty
  | .dec n => if n < 2 ^ 31 then .ok .int else .error (.unmodelled s!"the constant {n} (long)")
  | .decU n => if n < 2 ^ 32 then .ok .uint else if n < 2 ^ 64 then .ok .size else .error (.unmodelled s!"the constant {n}u")
  | .u64 n => if n < 2 ^ 64 then .ok .u64 else .error (.unmodelled s!"UINT64_C({n})")

def Lit.val : Lit → Nat
  | .dec n | .decU n | .u64 n => n

def arith (op : BinOp) (a b : V) : Except Err V := do
  let .num ta x := a | throw (.unmodelled s!"`{op.spell}` on a lean_object*")
  let .num tb y := b | throw (.unmodelled s!"`{op.spell}` on a lean_object*")
  match op with
  | .shl | .shr =>
    let t := ta.promote
    let w := t.bits.getD 64
    if y < 0 || y ≥ w then throw (.ub s!"a shift by {y} of a {w}-bit value (6.5.7p3)")
    if op == .shr then return .num t (x / 2 ^ y.toNat)
    let r := x * 2 ^ y.toNat
    if t.signed && (x < 0 || !inRange t r) then throw (.ub "a signed left shift that overflows (6.5.7p4)")
    return .num t (wrap t r)
  | _ =>
  let t := common ta tb
  let x := wrap t x
  let y := wrap t y
  let w := t.bits.getD 64
  let bit (f : Bool → Bool → Bool) : Int := wrap t (Nat.bitwise f (x % 2 ^ w).toNat (y % 2 ^ w).toNat)
  let cmp (c : Bool) : Except Err V := .ok (.num .int (if c then 1 else 0))
  match op with
  | .lt => cmp (x < y) | .le => cmp (x ≤ y) | .gt => cmp (x > y) | .ge => cmp (x ≥ y) | .eq => cmp (x == y) | .ne => cmp (x != y)
  | .land | .lor => throw (.unmodelled s!"`{op.spell}` evaluated on both sides")
  | .band => return .num t (bit (· && ·)) | .bor => return .num t (bit (· || ·)) | .bxor => return .num t (bit (· != ·))
  | .div | .mod =>
    if y == 0 then throw (.ub "a division by zero (6.5.5p5)")
    if t.signed && x == -2 ^ 31 && y == -1 then throw (.ub "INT_MIN / -1 (6.5.5p6)")
    return .num t (if op == .div then x.tdiv y else x.tmod y)
  | _ =>
    let r := match op with | .add => x + y | .sub => x - y | _ => x * y
    if t.signed && !inRange t r then throw (.ub s!"a signed overflow in `{op.spell}` (6.5p5)")
    return .num t (wrap t r)

structure Shadow where
  set : Array Bool := #[]
  sc : List (Nat × Ty) := []
  deriving Inhabited

structure Mem where
  st : Interp.St
  sh : Std.HashMap Nat Shadow := {}
  deriving Inhabited

def ofInterp : Interp.Err → Err
  | .fuel => .fuel
  | .refused w => .refused w
  | .bug w => .ub w

def onHeap (m : Mem) (x : Interp.M α) : Except Err (α × Mem) :=
  match x.run m.st with
  | .ok (a, st) => .ok (a, { m with st })
  | .error e => .error (ofInterp e)

def live (m : Mem) : V → Except Err (Nat × Cell)
  | .obj (.ref a) => match m.st.heap[a]? with
    | none => .error (.ub s!"a dangling pointer #{a}")
    | some c => if c.freed then .error (.ub s!"an access to the released cell #{a} (use after free)") else .ok (a, c)
  | .obj (.box _) => .error (.ub "a tagged scalar dereferenced")
  | _ => .error (.unmodelled "a pointer that is no lean_object*")

def tagOf : Obj → Nat
  | .ctor t _ _ => t
  | .clo .. => 245 | .arr _ => 246 | .sarr .. => 248 | .str _ => 249 | .nat _ | .bigint _ => 250 | .mref _ => 253

def getLE (d : ByteArray) (off n : Nat) : Nat := (List.range n).foldr (fun i acc => (d.get! (off + i)).toNat + 256 * acc) 0

def setLE (d : ByteArray) (off n v : Nat) : ByteArray := (List.range n).foldl (fun d i => d.set! (off + i) (UInt8.ofNat (v / 256 ^ i))) d

def scalarAt (n : Nat) (d : ByteArray) (off : Nat) (t : Ty) : Except Err Nat := do
  if off < n * 8 then throw (.ub s!"a scalar access at byte {off}, inside the {n} object fields")
  if off - n * 8 + t.bytes > d.size then throw (.ub s!"a scalar access at byte {off} past the cell's {d.size} scalar bytes")
  if off % t.bytes != 0 then throw (.ub s!"a misaligned {t.spell} access at byte {off} (6.3.2.3p7)")
  return off - n * 8

def readScalar (m : Mem) (v : V) (off : Nat) (t : Ty) : Except Err V := do
  let (a, c) ← live m v
  let .ctor _ os d := c.obj | throw (.ub "a scalar field read of an object that is no constructor")
  let i ← scalarAt os.size d off t
  if let some s := m.sh[a]? then
    unless s.sc.any fun (o, u) => o == off && u.canon == t.canon do
      throw (.ub s!"a read of the {t.spell} at byte {off} of #{a}, never written as one (uninitialised, or another effective type: 6.5p6-7)")
  return .num t (getLE d i t.bytes)

def writeScalar (m : Mem) (v : V) (off : Nat) (t : Ty) (x : V) : Except Err Mem := do
  let (a, c) ← live m v
  let .ctor tag os d := c.obj | throw (.ub "a scalar field write of an object that is no constructor")
  let i ← scalarAt os.size d off t
  let x ← num (← conv t x)
  let sh := m.sh.modify a fun s => { s with sc := (off, t) :: s.sc.filter fun (o, u) => o + u.bytes ≤ off || off + t.bytes ≤ o }
  return { st := { m.st with heap := m.st.heap.set! a { c with obj := .ctor tag os (setLE d i t.bytes (x % 2 ^ (8 * t.bytes)).toNat) } }, sh }

def release (m : Mem) : Nat → List Nat → Except Err Mem
  | _, [] => .ok m
  | 0, _ => .error .fuel
  | fuel + 1, a :: rest => do
    let (_, c) ← live m (.obj (.ref a))
    if c.persistent then return ← release m fuel rest
    if c.rc > 1 then return ← release { m with st := { m.st with heap := m.st.heap.set! a { c with rc := c.rc - 1 } } } fuel rest
    if (m.sh[a]?).any fun s => s.set.any (!·) then throw (.ub s!"a release of #{a}, whose object field lean_alloc_ctor left unset would be read")
    release { m with st := { m.st with heap := m.st.heap.set! a { c with rc := 0, freed := true } } } fuel (c.obj.children.flatMap Val.refs ++ rest)

def covered (objs n : Nat) (sc : List (Nat × Ty)) : Bool :=
  (List.range n).all fun i => sc.any fun (o, t) => o ≤ objs * 8 + i && objs * 8 + i < o + t.bytes

def settled (m : Mem) : Nat → List Nat → Except Err Unit
  | _, [] => .ok ()
  | 0, _ => .error .fuel
  | fuel + 1, a :: rest => do
    let (_, c) ← live m (.obj (.ref a))
    if let some s := m.sh[a]? then
      if s.set.any (!·) then throw (.ub s!"#{a} leaves the C with an object field lean_alloc_ctor left unset")
      if let .ctor _ os d := c.obj then
        unless covered os.size d.size s.sc do throw (.ub s!"#{a} leaves the C with a scalar byte never written")
    settled m fuel (c.obj.children.flatMap Val.refs ++ rest)

def rd (m : Mem) : Rd → List V → Except Err V
  | .box, [n] => do return .obj (.box ((← num (← conv .size n)).toNat % 2 ^ 63))
  | .unsignedToNat, [n] => do return .obj (.box (← num (← conv .uint n)).toNat)
  | .unbox, [.obj (.box n)] => .ok (.num .size n)
  | .unbox, [.obj _] => .error (.unmodelled "lean_unbox of a cell (its address as a number)")
  | .isScalar, [.obj (.box _)] => .ok (.num .bool 1)
  | .isScalar, [.obj (.ref _)] => .ok (.num .bool 0)
  | .objTag, [.obj (.box n)] => .ok (.num .uint (wrap .uint n))
  | .objTag, [o] | .ptrTag, [o] => do return .num .uint (tagOf (← live m o).2.obj)
  | .ctorGet, [o, i] => do
    let i := (← num (← conv .uint i)).toNat
    let (a, c) ← live m o
    let .ctor _ os _ := c.obj | throw (.ub "lean_ctor_get of an object that is no constructor")
    let some f := os[i]? | throw (.ub s!"lean_ctor_get {i} of a cell with {os.size} object fields")
    if (m.sh[a]?).any fun s => !(s.set[i]?.getD true) then throw (.ub s!"a read of object field {i} of #{a}, never written")
    return .obj f
  | .ctorGetUsize, [o, i] => do
    let i := (← num (← conv .uint i)).toNat
    let (_, c) ← live m o
    let .ctor _ os _ := c.obj | throw (.ub "lean_ctor_get_usize of an object that is no constructor")
    if i < os.size then throw (.ub s!"lean_ctor_get_usize {i} of an object field")
    readScalar m o (8 * i) .size
  | .ctorGetScalar t, [o, off] => do readScalar m o (← num (← conv .uint off)).toNat t
  | .unboxWord t, [o] => do
    let (_, c) ← live m o
    let .ctor _ os _ := c.obj | throw (.ub s!"lean_unbox_{t.suffix} of an object that is no box")
    unless os.isEmpty do throw (.ub s!"lean_unbox_{t.suffix} of a cell with object fields")
    readScalar m o 0 .u64
  | f, as => .error (.unmodelled s!"{f.spell} with {as.length} arguments")

def fx (m : Mem) : Fx → List V → Except Err (Option V × Mem)
  | .allocCtor, [tag, n, sz] => do
    let tag := (← num (← conv .uint tag)).toNat
    let n := (← num (← conv .uint n)).toNat
    let sz := (← num (← conv .uint sz)).toNat
    if tag > 243 || n ≥ 256 || sz ≥ 1024 then throw (.ub s!"lean_alloc_ctor({tag}, {n}, {sz}): past lean.h's bounds")
    let (v, m) ← onHeap m (Interp.alloc (.ctor tag (Array.replicate n (.box 0)) (ByteArray.mk (Array.replicate sz 0))))
    let .ref a := v | throw (.ub "internal: alloc")
    return (some (.obj v), { m with sh := m.sh.insert a { set := Array.replicate n false } })
  | .ctorSet, [o, i, x] => do
    let i := (← num (← conv .uint i)).toNat
    let (a, c) ← live m o
    let .ctor tag os d := c.obj | throw (.ub "lean_ctor_set of an object that is no constructor")
    unless i < os.size do throw (.ub s!"lean_ctor_set {i} of a cell with {os.size} object fields")
    let .obj x := x | throw (.unmodelled "lean_ctor_set of an integer")
    let heap := m.st.heap.set! a { c with obj := .ctor tag (os.set! i x) d }
    return (none, { st := { m.st with heap }, sh := m.sh.modify a fun s => { s with set := s.set.set! i true } })
  | .ctorSetUsize, [o, i, x] => do
    let i := (← num (← conv .uint i)).toNat
    let (_, c) ← live m o
    let .ctor _ os _ := c.obj | throw (.ub "lean_ctor_set_usize of an object that is no constructor")
    if i < os.size then throw (.ub s!"lean_ctor_set_usize {i} of an object field")
    return (none, ← writeScalar m o (8 * i) .size x)
  | .ctorSetScalar t, [o, off, x] => do return (none, ← writeScalar m o (← num (← conv .uint off)).toNat t x)
  | .boxWord _, [x] => do
    let x := (← num (← conv .u64 x)).toNat
    let (v, m) ← onHeap m (Interp.alloc (.ctor 0 #[] (setLE (ByteArray.mk (Array.replicate 8 0)) 0 8 x)))
    let .ref a := v | throw (.ub "internal: alloc")
    return (some (.obj v), { m with sh := m.sh.insert a { sc := [(0, .u64)] } })
  | .inc, [.obj (.box _)] | .dec, [.obj (.box _)] => .ok (none, m)
  | .incN, [.obj (.box _), _] => .ok (none, m)
  | .inc, [o] | .incRef, [o] => inc o 1
  | .incN, [o, n] | .incRefN, [o, n] => do inc o (← num (← conv .size n)).toNat
  | .dec, [o] | .decRef, [o] => do
    let (a, _) ← live m o
    return (none, ← release m (2 ^ 63) [a])
  | .unreachable, [] => .error (.abort "lean_internal_panic_unreachable")
  | f, as => .error (.unmodelled s!"{f.spell} with {as.length} arguments")
where
  inc (o : V) (n : Nat) : Except Err (Option V × Mem) := do
    let (a, c) ← live m o
    if c.persistent then return (none, m)
    return (none, { m with st := { m.st with heap := m.st.heap.set! a { c with rc := c.rc + n } } })

abbrev Env := Std.HashMap String (Ty × Option V)

def Rd.ty : Rd → Ty
  | .box | .unsignedToNat | .ctorGet => .obj
  | .unbox | .ctorGetUsize => .size
  | .isScalar => .bool
  | .objTag | .ptrTag => .uint
  | .ctorGetScalar t | .unboxWord t => t

def tyOf (env : Env) : Expr → Except Err Ty
  | .var x => match env[x]? with
    | some (t, _) => .ok t
    | none => .error (.unmodelled s!"the undeclared variable {x}")
  | .lit l => l.ty
  | .sizeof _ => .ok .size
  | .paren e | .unreachableIf _ e => tyOf env e
  | .cast t _ => .ok t
  | .bin op a b | .tbin op a b => match op with
    | .lt | .le | .gt | .ge | .eq | .ne | .land | .lor => .ok .int
    | .shl | .shr => return (← tyOf env a).promote
    | _ => return common (← tyOf env a) (← tyOf env b)
  | .not _ => .ok .int
  | .cond _ a b => do
    let ta ← tyOf env a
    let tb ← tyOf env b
    if ta == .obj && tb == .obj then return .obj
    if ta.bits.isNone || tb.bits.isNone then throw (.unmodelled "a conditional of a pointer and an integer")
    return common ta tb
  | .rd f _ => .ok f.ty
  | .raw t => .error (.unmodelled t)
  | .call .. | .str _ | .member .. | .arrow .. | .index .. | .addr _ | .deref _ | .compl _ | .braces _ | .desig .. | .pat .. | .neg _ =>
    .error (.unmodelled "C outside the model")

mutual
def eval (m : Mem) (env : Env) : Expr → Except Err V
  | .var x => match env[x]? with
    | some (_, some v) => .ok v
    | some (_, none) => .error (.ub s!"a read of the uninitialised variable {x} (6.3.2.1p2)")
    | none => .error (.unmodelled s!"the undeclared variable {x}")
  | .lit l => do return .num (← l.ty) l.val
  | .sizeof _ => .ok (.num .size 8)
  | .paren e => eval m env e
  | .cast t e => do conv t (← eval m env e)
  | .not e => do return .num .int (if (← num (← eval m env e)) == 0 then 1 else 0)
  | .bin .land a b => do
    if (← num (← eval m env a)) == 0 then return .num .int 0
    return .num .int (if (← num (← eval m env b)) == 0 then 0 else 1)
  | .bin .lor a b => do
    if (← num (← eval m env a)) != 0 then return .num .int 1
    return .num .int (if (← num (← eval m env b)) == 0 then 0 else 1)
  | .bin op a b => do arith op (← eval m env a) (← eval m env b)
  | .tbin op a b => do arith op (← eval m env a) (← eval m env b)
  | e@(.cond c a b) => do
    let t ← tyOf env e
    if (← num (← eval m env c)) != 0 then conv t (← eval m env a) else conv t (← eval m env b)
  | .rd f as => do rd m f (← evalList m env as)
  | .unreachableIf c e => do
    if (← num (← eval m env c)) != 0 then throw (.ub "__builtin_unreachable reached")
    eval m env e
  | .raw t => .error (.unmodelled t)
  | .call .. | .str _ | .member .. | .arrow .. | .index .. | .addr _ | .deref _ | .compl _ | .braces _ | .desig .. | .pat .. | .neg _ =>
    .error (.unmodelled "C outside the model")

def evalList (m : Mem) (env : Env) : List Expr → Except Err (List V)
  | [] => .ok []
  | e :: es => do return (← eval m env e) :: (← evalList m env es)
end

inductive Kont where
  | stop
  | seq (rest : List Stmt) (k : Kont)
  | block (decls : List String) (k : Kont)
  | switch (k : Kont)
  | loop (body : Stmt) (k : Kont)
  | forStep (c : Expr) (step : List Stmt) (body : Stmt) (k : Kont)
  | forTest (c : Expr) (step : List Stmt) (body : Stmt) (k : Kont)
  deriving Inhabited

def Kont.unloop : Kont → Option (List Stmt × Kont × Stmt)
  | .stop | .forTest .. => none
  | .seq _ k | .block _ k | .switch k => k.unloop
  | .loop b k => some ([b], .loop b k, b)
  | .forStep c st b k => some (st, .forTest c st b k, b)

def declsOf (ss : List Stmt) : List String := ss.filterMap fun | .decl _ x _ => some x | _ => none

mutual
def Stmt.decls : Stmt → List String
  | .decl _ x _ => [x]
  | .block ss | .loop _ ss => Stmt.declsList ss
  | .switch _ arms => Stmt.declsArms arms
  | .forLoop i _ _ b => Stmt.declsList i ++ b.decls
  | _ => []

def Stmt.declsList : List Stmt → List String
  | [] => []
  | s :: ss => s.decls ++ Stmt.declsList ss

def Stmt.declsArms : List (Option Nat × Stmt) → List String
  | [] => []
  | (_, s) :: as => s.decls ++ Stmt.declsArms as
end

def armStmts (arms : List (Option Nat × Stmt)) : List Stmt := arms.map (·.2)

mutual
def findStmt (l : String) : Stmt → Kont → Option (List Stmt × Kont)
  | .label l', k => if l == l' then some ([], k) else none
  | .block ss, k => findList l ss (.block (declsOf ss) k)
  | .switch _ arms, k => findArms l arms (.switch k)
  | .loop _ ss, k => findList l ss (.block (declsOf ss) (.loop (.block ss) k))
  | _, _ => none

def findList (l : String) : List Stmt → Kont → Option (List Stmt × Kont)
  | [], _ => none
  | s :: rest, k => (findStmt l s (.seq rest k)).orElse fun _ => findList l rest k

def findArms (l : String) : List (Option Nat × Stmt) → Kont → Option (List Stmt × Kont)
  | [], _ => none
  | (_, s) :: as, k => (findStmt l s (.seq (armStmts as) k)).orElse fun _ => findArms l as k
end

inductive Dst where
  | none
  | var (x : String)
  | ret
  deriving Inhabited

structure Frame where
  fn : Fn
  env : Env
  todo : List Stmt
  k : Kont
  dst : Dst
  deriving Inhabited

structure State where
  mem : Mem
  frames : List Frame
  done : Option V := none
  deriving Inhabited

abbrev Rt := Lean.Name → Option (Nat → List Val → Interp.M Val)

def toVal : V → Val
  | .num t n => .int (UInt64.ofNat (n % 2 ^ t.bits.getD 64).toNat)
  | .obj v => v

def ofVal (t : Ty) : Val → Except Err V
  | .int n => conv t (.num .u64 n.toNat)
  | v@(.box _) | v@(.ref _) => conv t (.obj v)
  | _ => .error (.unmodelled "a float, struct or sum value of a runtime function")

def setVar (f : Frame) (x : String) (v : V) : Except Err Frame := do
  let some (t, _) := f.env[x]? | throw (.unmodelled s!"the undeclared variable {x}")
  return { f with env := f.env.insert x (t, some (← conv t v)) }

def enter (fn : Fn) (vs : List V) (dst : Dst) : Except Err Frame := do
  unless fn.modelled do throw (.unmodelled s!"the function {fn.sym}")
  unless fn.params.length == vs.length do throw (.ub s!"a call of {fn.sym} with {vs.length} arguments")
  let env ← (fn.params.zip vs).foldlM (init := (fn.locals.foldl (fun e (t, x) => e.insert x (t, none)) {} : Env))
    fun e ((t, x), v) => do return e.insert x (t, some (← conv t v))
  return { fn, env, todo := fn.body, k := .stop, dst }

def retTo (v : V) (dst : Dst) : List Frame → Except Err (List Frame × Option V)
  | [] => .ok ([], some v)
  | g :: rest => match dst with
    | .none => .ok (g :: rest, none)
    | .var x => do return ((← setVar g x v) :: rest, none)
    | .ret => do retTo (← conv g.fn.ret v) g.dst rest

def step (p : List Fn) (rt : Rt) (fuel : Nat) (s : State) : Except Err State := do
  if s.mem.st.steps == 0 then throw .fuel
  let s := { s with mem := { s.mem with st := { s.mem.st with steps := s.mem.st.steps - 1 } } }
  let f :: below := s.frames | throw (.unmodelled "no running function")
  let m := s.mem
  let next (f : Frame) : Except Err State := .ok { s with frames := f :: below }
  let back (v : V) (fr : List Frame) (dst : Dst) : Except Err State := do
    let (frames, done) ← retTo v dst fr
    return { s with frames, done }
  match f.todo with
  | [] => match f.k with
    | .stop => throw (.ub s!"the end of {f.fn.sym}, which returns a value, reached (6.9.1p12)")
    | .seq ss k => next { f with todo := ss, k }
    | .block ds k => next { f with env := ds.foldl (fun e x => e.modify x fun (t, _) => (t, none)) f.env, k }
    | .switch k => next { f with k }
    | .loop b k => next { f with todo := [b], k := .loop b k }
    | .forStep c st b k => next { f with todo := st, k := .forTest c st b k }
    | .forTest c st b k =>
      if (← num (← eval m f.env c)) != 0 then next { f with todo := [b], k := .forStep c st b k }
      else next { f with k }
  | st :: todo =>
  let f := { f with todo }
  let call (c : Callee) (vs : List V) (dst : Dst) : Except Err State := do
    match c with
    | .fn sym =>
      let some g := p.find? (·.sym == sym) | throw (.unmodelled s!"a call of {sym}, which the program does not define")
      return { s with frames := (← enter g vs dst) :: f :: below }
    | .ext sym fn =>
      let some r := rt fn | throw (.unmodelled s!"a call of {sym} ({fn}), which has no meaning here")
      settled m (2 ^ 63) ((vs.map toVal).flatMap Val.refs)
      let (v, mem) ← onHeap m (r fuel (vs.map toVal))
      let s := { s with mem }
      match dst with
      | .none => return { s with frames := f :: below }
      | .var x =>
        let some (t, _) := f.env[x]? | throw (.unmodelled s!"the undeclared variable {x}")
        return { s with frames := (← setVar f x (← ofVal t v)) :: below }
      | .ret => let (frames, done) ← retTo (← ofVal f.fn.ret v) f.dst below; return { s with frames, done }
    | .fx op =>
      let (v?, mem) ← fx m op vs
      let s := { s with mem }
      match dst, v? with
      | .none, _ => return { s with frames := f :: below }
      | .var x, some v => return { s with frames := (← setVar f x v) :: below }
      | .ret, some v => let (frames, done) ← retTo (← conv f.fn.ret v) f.dst below; return { s with frames, done }
      | _, none => throw (.unmodelled s!"the result of {op.spell}, which has none")
    | .c _ => throw (.unmodelled "a call of a C function outside the model")
  match st with
  | .expr _ | .set .. | .when .. | .ite .. | .retVoid | .brk | .staticAssert .. => throw (.unmodelled "C outside the model")
  | .cont =>
    let some (todo, k, b) := f.k.unloop | throw (.unmodelled "continue outside a loop")
    next { f with todo, k, env := b.decls.foldl (fun e x => e.modify x fun (t, _) => (t, none)) f.env }
  | .forLoop i c st b => next { f with todo := i, k := .forTest c st b (.block (declsOf i) (.seq f.todo f.k)) }
  | .loop _ ss => next { f with todo := [.block ss], k := .loop (.block ss) (.seq f.todo f.k) }
  | .assign x e => next (← setVar f x (← eval m f.env e))
  | .decl t x e =>
    unless t.modelled do throw (.unmodelled s!"a variable of type {t.spell}")
    next { f with env := f.env.insert x (t, some (← conv t (← eval m f.env e))) }
  | .call x c as => call c (← evalList m f.env as) (match x with | some x => .var x | none => .none)
  | .retCall _ c as => call c (← evalList m f.env as) .ret
  | .block ss => next { f with todo := ss, k := .block (declsOf ss) (.seq f.todo f.k) }
  | .switch e arms =>
    let n ← num (← conv (← tyOf f.env e).promote (← eval m f.env e))
    let i := (arms.findIdx? fun a => a.1.any (fun c => (c : Int) == n)).orElse fun _ => arms.findIdx? (·.1.isNone)
    match i with
    | some i => next { f with todo := armStmts (arms.drop i), k := .switch (.seq f.todo f.k) }
    | none => next f
  | .label _ => next f
  | .goto l =>
    let some (ss, k) := findList l f.fn.body .stop | throw (.unmodelled s!"goto {l}: no such label")
    let ds := Stmt.declsList f.fn.body
    next { f with todo := ss, k, env := ds.foldl (fun e x => e.modify x fun (t, _) => (t, none)) f.env }
  | .ret e => back (← conv f.fn.ret (← eval m f.env e)) below f.dst
  | .unreachableIf c =>
    if (← num (← eval m f.env c)) != 0 then throw (.ub "__builtin_unreachable reached")
    next f

def steps (p : List Fn) (rt : Rt) (fuel : Nat) : Nat → State → Except Err State
  | 0, _ => .error .fuel
  | n + 1, s => if s.done.isSome then .ok s else do steps p rt fuel n (← step p rt fuel s)

structure Run where
  result : Except Err OV
  panics : Nat := 0
  out : String := ""
  leaked : Nat := 0

def Run.obs (r : Run) : Option OV × Nat × String × Nat := (r.result.toOption, r.panics, r.out, r.leaked)

def run (p : List Fn) (rt : Rt) (heap0 : Array Cell) (consts0 : Std.HashMap Lean.Name Val) (sym : String) (borrowed : List Bool)
    (args : List OV) (steps : Nat) (fuel : Nat) : Run :=
  let go : Except Err (OV × Mem) := do
    let (vs, m) ← onHeap { st := { steps, heap := heap0, consts := consts0 } } (args.mapM (Interp.materialize fuel))
    let some fn := p.find? (·.sym == sym) | throw (.unmodelled s!"{sym} is not in the program")
    let args ← (fn.params.zip vs).mapM fun ((t, _), v) => ofVal t v
    let s ← C.steps p rt fuel (steps + 1) { mem := m, frames := [← enter fn args .none] }
    let some r := s.done | throw .fuel
    let m ← (vs.zip borrowed).foldlM (init := s.mem) fun m (a, b) => if b then release m (2 ^ 63) a.refs else pure m
    let r := toVal r
    settled m (2 ^ 63) r.refs
    let (o, m) ← onHeap m (Interp.observe fuel r)
    let m ← release m (2 ^ 63) r.refs
    return (o, m)
  match go with
  | .ok (o, m) => { result := .ok o, panics := m.st.panics.size, out := m.st.out,
                    leaked := m.st.heap.foldl (fun n c => if c.freed || c.persistent then n else n + 1) 0 }
  | .error e => { result := .error e }

def Item.fns (items : List Item) : List Fn := items.filterMap fun | .fn f => some f | .proto .. | .global .. | .staticAssert .. => none

def Modelled (items : List Item) : Prop :=
  let fs := Item.fns items
  (∀ f ∈ fs, f.modelled = true) ∧ (∀ f ∈ fs, ∀ g ∈ Stmt.callsList f.body, ∃ h ∈ fs, h.sym = g) ∧ (fs.map (·.sym)).Nodup

end Hpl.C
end

section
namespace Hpl.EmitC

structure EmitOpts where
  restrict : Bool := true
  inout : Bool := true
  slotOn : Bool := true
  native : Bool := true
  keep : Bool := true
  certify : Bool := false
  eagerReuse : Bool := true
  parallel : Bool := true
  aggRegs : Nat := 2
  regBytes : Nat := 8
  layout : Gear.Layout.Data := .lp64
  deriving Hashable

structure EmitIn where
  opts : EmitOpts := {}
  prof : Option (List (Lean.Name × String)) := none
  trace : Option (List String) := none
  dbg : Option (List (Lean.Name × String)) := none
  sp : Bool := false
  defer : List (String × Nat) := []
  exports : List (Lean.Name × String) := []
  boxed : List (Lean.Name × String) := []

def EmitIn.symOf (e : EmitIn) (symOf : Lean.Name → Except String String) (n : Lean.Name) : Except String String :=
  match e.exports.lookup n with
  | some s => .ok s
  | none => symOf n

end Hpl.EmitC
end
