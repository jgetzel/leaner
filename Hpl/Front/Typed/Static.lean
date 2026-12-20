module

public import Hpl.Front.Typed.Transport
public import Hpl.Front.IR.Decl

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

def Emit.literal (bits : Nat) : LitValue → Ty × Lit
  | .nat n => (.obj, .nat n)
  | .uint8 v => (.u8, .int .u8 v.toNat)
  | .uint16 v => (.u16, .int .u16 v.toNat)
  | .uint32 v => (.u32, .int .u32 v.toNat)
  | .uint64 v => (.u64, .int .u64 v.toNat)
  | .usize v => (.usize, .int .usize (Ty.usize.wrapOn bits v.toNat))
  | .str s => (.obj, .str s)

structure StaticArray where
  name : Name
  symbol : String
  key : Ty.Lean
  elem : Ty
  values : Array Nat

namespace StaticArray

def operation? (facts : Transport.Facts) (n : Name) (app : Application) : Option AOp := do
  let row ← Provenance.primitive? n facts.abi[n]? facts.standard[n]?
  let .arr .arr op := row.op | none
  guard (app.extra == 0 && app.dynamic?.isNone && app.residual.arity == 0 &&
    (row.layout n).length == app.args.size && app.args.all (·.castFrom?.isNone))
  return op

def arg? (n : Name) (app : Application) (role : Prim.Role) : Option FVarId := do
  let op ← app.args[← Prim.arg? n role]?
  let .fvar x := op.arg | none
  guard (op.role == .value)
  return x

private abbrev Scalars := FVarIdMap (Ty × Nat)
private abbrev Arrays := FVarIdMap (Nat × List Nat)

private def bits? (symbol : String) (arg : Ty × Nat) : Option (Ty × Nat) := do
  match symbol, arg with
  | "lean_float_of_bits", (.u64, v) =>
    guard (!(Float.ofBits v.toUInt64).isNaN)
    return (.f64, v)
  | "lean_float32_of_bits", (.u32, v) =>
    guard (!(Float32.ofBits v.toUInt32).isNaN)
    return (.f32, v)
  | _, _ => catchall% none

private def values? (facts : Transport.Facts) (bits : Nat) (elem : Ty) (lits : Scalars) (arrays : Arrays)
    (body : Body) : Option (Array Nat) := do
  match body with
  | .ret x => return (← arrays.get? x).2.reverse.toArray
  | .let b v k =>
    let x := b.fvarId
    match v with
    | .lit (.nat _) | .erased => values? facts bits elem lits arrays k
    | .lit l =>
      let (t, .int _ v) := Emit.literal bits l | none
      values? facts bits elem (lits.insert x (t, v)) arrays k
    | .alias y =>
      if let some ys := arrays.get? y then values? facts bits elem lits (arrays.insert x ys) k
      else values? facts bits elem (lits.insert x (← lits.get? y)) arrays k
    | .const n a none none =>
      match operation? facts n a with
      | some .mkEmpty => values? facts bits elem lits (arrays.insert x (0, [])) k
      | some .push =>
        let (length, xs) ← arrays.get? (← arg? n a .arr)
        let (t, v) ← lits.get? (← arg? n a .val)
        guard (t == elem && length < 4096)
        values? facts bits elem lits (arrays.insert x (length + 1, v :: xs)) k
      | none =>
        let #[op] := a.args | none
        let .fvar y := op.arg | none
        guard (op.castFrom?.isNone && a.extra == 0 && a.residual.arity == 0)
        let scalar ← bits? (← Provenance.runtimeSymbol? facts.abi[n]? facts.standard[n]?) (← lits.get? y)
        values? facts bits elem (lits.insert x scalar) arrays k
      | _ => none
    | _ => none
  | _ => none

def tables (p : LiftedProgram) (facts : Transport.Facts) (bits : Nat) : Std.HashMap Name StaticArray := Id.run do
  let mut out := {}
  for d in p.input.base.decls do
    unless d.decl.params.isEmpty && !d.publicOpaque do continue
    let n := d.decl.name
    let some sig := p.signatures[n]? | continue
    let t := sig.result.storage.consumeMData
    unless sig.safe && t.isAppOfArity ``Array 1 do continue
    let some abi := p.input.abi[n]? | continue
    let a := abi.attrs
    if a.init || a.isExtern || a.cffi.isSome || a.implementedBy.isSome || abi.symbol.isEmpty then continue
    let some body := p.bodies[n]? | continue
    let .ok key := facts.runtimeKey t.appArg! | continue
    let .ok elem := facts.physical t.appArg! | continue
    unless elem.isScalar do continue
    let some values := values? facts bits elem {} {} body | continue
    if values.isEmpty then continue
    out := out.insert n { name := n, symbol := abi.symbol, key, elem, values }
  return out

def reader (t : StaticArray) (total : Bool) : ExtFn :=
  { name := .str t.name (if total then "_hpl_static_at" else "_hpl_static_get")
    kind := .static t.symbol t.elem t.values, total
    params := [{ ty := t.elem, borrow := false, erased := false }, { ty := .obj, borrow := true, erased := false }]
    ret := t.elem, keys := some ([t.key, .natTy], t.key) }

end StaticArray
end Hpl.Typed
