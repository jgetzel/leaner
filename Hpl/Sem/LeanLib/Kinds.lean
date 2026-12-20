module

public import Hpl.Sem.Interp
public import Hpl.Front.LeanScalar
public import Lean.Meta.Basic
import Lean.Compiler.LCNF.ToImpureType

public section

open Lean Compiler.LCNF Meta

namespace Hpl.LeanLib
open Interp

inductive K where
  | erased | opaque | sc (s : Sc) | nat | int | str | bytes | floats | unit
  | array (e : K) | list (e : K) | option (e : K) | prod (a b : K)
  deriving Inhabited, BEq

partial def kindOf (tvars : List FVarId) (t : Lean.Expr) : MetaM (Option K) := do
  let t ← whnfR t
  if let .fvar f := t then return if tvars.contains f then some .opaque else none
  if t.isSort || (← isProp t) then return some .erased
  if (← isType t) && t.isForall then
    return if ← forallTelescopeReducing t fun _ b => return (← whnfR b).isSort then some .erased else none
  if let .const c _ := t then
    if let some s := Sc.ofConst? true c then return some (.sc s)
  match t.getAppFn, t.getAppArgs with
  | .const ``Decidable _, #[_] => return some (.sc .bool)
  | .const ``Nat _, #[] => return some .nat
  | .const ``Int _, #[] => return some .int
  | .const ``String _, #[] => return some .str
  | .const ``ByteArray _, #[] => return some .bytes
  | .const ``FloatArray _, #[] => return some .floats
  | .const ``Unit _, #[] | .const ``PUnit _, #[] => return some .unit
  | .const ``Array _, #[e] => return (← kindOf tvars e).map .array
  | .const ``List _, #[e] => return (← kindOf tvars e).map .list
  | .const ``Option _, #[e] => return (← kindOf tvars e).map .option
  | .const ``Prod _, #[a, b] =>
    let some ka ← kindOf tvars a | return none
    let some kb ← kindOf tvars b | return none
    return some (.prod ka kb)
  | .const c _, _ =>
    if (← isProof t) then return some .erased
    if let some info ← hasTrivialImpureStructure? c then
      if let some (.ctorInfo cv) := (← getEnv).find? info.ctorName then
        if t.getAppArgs.size == cv.numParams then
          let ty ← Meta.instantiateForall (← instantiateTypeLevelParams cv.toConstantVal t.getAppFn.constLevels!) t.getAppArgs
          return ← forallTelescopeReducing ty fun xs _ => do
            let some x := xs[info.fieldIdx]? | return none
            kindOf tvars (← inferType x)
    return none
  | _, _ => if (← isProof t) then return some .erased else return none
where
  isProof (t : Lean.Expr) : MetaM Bool := do try isProp (← inferType t) catch _ => return false

structure Arg where
  k : K
  prop : Bool
  deriving Inhabited

def sigOf (ty : Lean.Expr) : MetaM (Option (Array Arg × K)) :=
  forallTelescope ty fun xs body => do
    let mut tvars := []
    let mut ks := #[]
    for x in xs do
      let ty ← inferType x
      if (← isType x) && !(← isProp ty) then tvars := x.fvarId! :: tvars
      let some k ← kindOf tvars ty | return none
      if (← x.fvarId!.getBinderInfo).isInstImplicit then return none
      ks := ks.push { k, prop := ← isProp ty }
    let some rk ← kindOf tvars body | return none
    return some (ks, rk)

private def K.enc : K → String
  | .erased => "e" | .opaque => "o" | .sc t => "s".push t.tag | .nat => "n" | .int => "i" | .str => "t"
  | .bytes => "y" | .floats => "x" | .unit => "u"
  | .array e => "A" ++ e.enc | .list e => "L" ++ e.enc | .option e => "O" ++ e.enc | .prod a b => "P" ++ a.enc ++ b.enc

def encSig (ks : Array Arg) (rk : K) : String :=
  String.join (ks.toList.map fun a => (if a.prop then "!" else "") ++ a.k.enc) ++ ">" ++ rk.enc

private def K.dec : Nat → List Char → Option (K × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: cs => match c with
    | 'e' => some (.erased, cs) | 'o' => some (.opaque, cs) | 'n' => some (.nat, cs) | 'i' => some (.int, cs)
    | 't' => some (.str, cs) | 'y' => some (.bytes, cs) | 'x' => some (.floats, cs) | 'u' => some (.unit, cs)
    | 's' => match cs with
      | t :: cs => (Sc.ofTag? t).map fun t => (.sc t, cs)
      | [] => none
    | 'A' => (K.dec f cs).map fun (e, cs) => (.array e, cs)
    | 'L' => (K.dec f cs).map fun (e, cs) => (.list e, cs)
    | 'O' => (K.dec f cs).map fun (e, cs) => (.option e, cs)
    | 'P' => do
      let (a, cs) ← K.dec f cs
      let (b, cs) ← K.dec f cs
      return (.prod a b, cs)
    | _ => none

private def decArgs : Nat → List Char → Array Arg → Option (Array Arg × K)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, '>' :: cs, acc => (K.dec cs.length cs).bind fun (rk, rest) => if rest.isEmpty then some (acc, rk) else none
  | f + 1, cs, acc =>
    let (prop, cs) := match cs with | '!' :: cs => (true, cs) | cs => (false, cs)
    match K.dec cs.length cs with
    | some (k, cs) => decArgs f cs (acc.push { k, prop })
    | none => none

def decSig (s : String) : Option (Array Arg × K) := decArgs (s.length + 1) s.toList #[]

def scalarK : K → Option Ty
  | .sc t => some t.ty
  | _ => none

mutual
private unsafe def toRtImpl (fuel : Nat) (k : K) (v : Val) : M NonScalar := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match k, v with
  | .erased, _ | .unit, _ => return unsafeCast (0 : Nat)
  | .opaque, v => return unsafeCast v
  | .sc .bool, .int n | .sc .u8, .int n => return unsafeCast n.toUInt8
  | .sc .u16, .int n => return unsafeCast n.toUInt16
  | .sc .u32, .int n | .sc .char, .int n => return unsafeCast n.toUInt32
  | .sc .u64, .int n => return unsafeCast n
  | .sc .usize, .int n => return unsafeCast n.toUSize
  | .sc .f64, .f64 x => return unsafeCast x
  | .sc .f32, .f32 x => return unsafeCast x
  | .nat, v => return unsafeCast (← natVal v)
  | .int, v => return unsafeCast (← leanInt v)
  | .str, v => match ← getObj v with
    | .str s => return unsafeCast s
    | _ => bug "String expected"
  | .bytes, v => return unsafeCast (ByteArray.mk ((← elems v).map fun | .int n => n.toUInt8 | _ => 0))
  | .floats, v => return unsafeCast (FloatArray.mk ((← elems v).map fun | .f64 x => x | _ => 0))
  | .array e, v => return unsafeCast (← (← elems v).mapM (toRtObjImpl fuel e))
  | .list e, v => return unsafeCast (← listOfImpl fuel e v)
  | .option _, .box 0 => return unsafeCast (none : Option NonScalar)
  | .option e, v => match ← getObj v with
    | .ctor 1 #[x] _ => return unsafeCast (some (← toRtObjImpl fuel e x))
    | _ => bug "Option expected"
  | .prod a b, v => match ← getObj v with
    | .ctor 0 #[x, y] _ => return unsafeCast ((← toRtObjImpl fuel a x, ← toRtObjImpl fuel b y) : NonScalar × NonScalar)
    | _ => bug "Prod expected"
  | .sc _, _ => bug "value does not match the Lean type"
private unsafe def toRtObjImpl (fuel : Nat) (k : K) (v : Val) : M NonScalar := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match scalarK k with
  | some t => toRtImpl fuel k (← unboxScalar t v)
  | none => toRtImpl fuel k v
private unsafe def listOfImpl (fuel : Nat) (e : K) (v : Val) : M (List NonScalar) := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match v with
  | .box 0 => return []
  | v => match ← getObj v with
    | .ctor 1 #[h, t] _ => return (← toRtObjImpl fuel e h) :: (← listOfImpl fuel e t)
    | _ => bug "List expected"
end

mutual
private unsafe def ofRtImpl (fuel : Nat) (k : K) (o : NonScalar) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match k with
  | .erased | .unit => return .box 0
  | .opaque => return unsafeCast o
  | .sc .bool => return .int (if (unsafeCast o : Bool) then 1 else 0)
  | .sc .u8 => return .int (unsafeCast o : UInt8).toUInt64
  | .sc .u16 => return .int (unsafeCast o : UInt16).toUInt64
  | .sc .u32 | .sc .char => return .int (unsafeCast o : UInt32).toUInt64
  | .sc .u64 => return .int (unsafeCast o : UInt64)
  | .sc .usize => return .int (unsafeCast o : USize).toUInt64
  | .sc .f64 => return .f64 (unsafeCast o : Float)
  | .sc .f32 => return .f32 (unsafeCast o : Float32)
  | .nat => mkNat (unsafeCast o : Nat)
  | .int => mkLeanInt (unsafeCast o : Int)
  | .str => alloc (.str (unsafeCast o : String))
  | .bytes => alloc (.sarr .u8 ((unsafeCast o : ByteArray).data.map fun b => .int b.toUInt64))
  | .floats => alloc (.sarr .f64 ((unsafeCast o : FloatArray).data.map .f64))
  | .array e => alloc (.arr (← (unsafeCast o : Array NonScalar).mapM (ofRtObjImpl fuel e)))
  | .list e => (unsafeCast o : List NonScalar).foldrM (init := Val.box 0) fun x t => do
      alloc (.ctor 1 #[← ofRtObjImpl fuel e x, t] .empty)
  | .option e => match (unsafeCast o : Option NonScalar) with
    | none => return .box 0
    | some x => alloc (.ctor 1 #[← ofRtObjImpl fuel e x] .empty)
  | .prod a b =>
    let (x, y) := (unsafeCast o : NonScalar × NonScalar)
    alloc (.ctor 0 #[← ofRtObjImpl fuel a x, ← ofRtObjImpl fuel b y] .empty)
private unsafe def ofRtObjImpl (fuel : Nat) (k : K) (o : NonScalar) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match scalarK k with
  | some t => boxScalar t (← ofRtImpl fuel k o)
  | none => ofRtImpl fuel k o
end

@[implemented_by toRtImpl] private opaque toRt (fuel : Nat) (k : K) (v : Val) : M NonScalar

@[implemented_by ofRtImpl] private opaque ofRt (fuel : Nat) (k : K) (o : NonScalar) : M Val

private unsafe def applyRtImpl (f : NonScalar) : List NonScalar → Option NonScalar
  | [a] => some ((unsafeCast f : NonScalar → NonScalar) a)
  | [a, b] => some ((unsafeCast f : NonScalar → NonScalar → NonScalar) a b)
  | [a, b, c] => some ((unsafeCast f : NonScalar → NonScalar → NonScalar → NonScalar) a b c)
  | [a, b, c, d] => some ((unsafeCast f : NonScalar → NonScalar → NonScalar → NonScalar → NonScalar) a b c d)
  | [a, b, c, d, e] => some ((unsafeCast f : NonScalar → NonScalar → NonScalar → NonScalar → NonScalar → NonScalar) a b c d e)
  | _ => none

@[implemented_by applyRtImpl] private opaque applyRt (f : NonScalar) (args : List NonScalar) : Option NonScalar

def callWords (n : Lean.Name) (args : List Val) : M Nat := do
  match n, args with
  | ``Nat.pow, [m, e] => return ((← natVal m).log2 + 1) * (← natVal e) / 64
  | ``Nat.shiftLeft, [m, s] => return ((← natVal m).log2 + (← natVal s)) / 64
  | ``Float.ofScientific, [m, _, e] | ``Float32.ofScientific, [m, _, e] => return ((← natVal m).log2 + 4 * (← natVal e)) / 64
  | ``Array.emptyWithCapacity, [_, c] | ``Array.mkEmpty, [_, c] | ``FloatArray.emptyWithCapacity, [c] =>
    return ← natVal c
  | ``ByteArray.emptyWithCapacity, [c] => return (← natVal c) / 8
  | _, _ => return 0

def usableSig (arity : Nat) (proofs : Bool) : Option (Array Arg × K) → Option (Array K × K)
  | some (ks, rk) =>
    if ks.size == arity && ks.size > 0 && (proofs || !ks.any (·.prop)) then some (ks.map (·.k), rk) else none
  | none => none

def mkLeanPrim (n : Lean.Name) (f : NonScalar) (ks : Array K) (rk : K) : Prim × Bool :=
  let sized := ks.contains .nat && (rk matches .list _ | .array _)
  (fun _ args => do
    room (← callWords n args)
    if sized then room ((← (ks.toList.zip args).filterMapM fun (k, a) => if k matches .nat then some <$> natVal a else pure none).sum)
    let os ← (ks.toList.zip args).mapM fun (k, a) => toRt 100000 k a
    let some r := applyRt f os | refuse s!"`{n}`: more than 5 arguments"
    ofRt 100000 rk r, sized)

end Hpl.LeanLib
