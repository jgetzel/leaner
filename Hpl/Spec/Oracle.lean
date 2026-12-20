module

public import Hpl.Sem.Interp

public section

namespace Hpl.Oracle
open Interp

def ioOk (v : Val) : M Val := alloc (.ctor 0 #[v] .empty)

def stdoutPutStr : Lean.Name := `_hpl_oracle.putStr

def ugets : List (Lean.Name × Nat × Nat × Bool) :=
  Prim.table (· matches .arr _ .get | .arr _ .uget | .arr _ .getBor | .arr _ .ugetBor) fun r =>
    match r.arg? .arr, r.arg? .idx with
    | some a, some i => some (r.name, a, i, r.op matches .arr _ .uget | .arr _ .ugetBor)
    | _, _ => none
def usets : List (Lean.Name × Nat × Nat × Nat × Bool) :=
  Prim.table (· matches .arr _ .set | .arr _ .uset) fun r =>
    match r.arg? .arr, r.arg? .idx, r.arg? .val with
    | some a, some i, some v => some (r.name, a, i, v, r.op matches .arr _ .uset)
    | _, _, _ => none

def swapPrim (n : Lean.Name) (usize : Bool) : Lean.Name × Prim := (n, fun _ args => swapModel n usize args)

def ugetPrim (n : Lean.Name) (ai ii : Nat) (u : Bool) : Prim := fun _ args => do
  let xs ← elems args[ai]!
  let i ← idxOf args[ii]! u
  let some x := xs[i]? | bug s!"{n}: index {i} out of bounds (size {xs.size}) despite its proof"
  return x

def usetPrim (n : Lean.Name) (ai ii vi : Nat) (u : Bool) : Prim := fun _ args => do
  let a := args[ai]!
  let xs ← elems a
  let i ← idxOf args[ii]! u
  unless i < xs.size do bug s!"{n}: index {i} out of bounds (size {xs.size}) despite its proof"
  match ← getObj a with
  | .sarr e _ => alloc (.sarr e (xs.set! i args[vi]!))
  | _ => alloc (.arr (xs.set! i args[vi]!))

def checkedPrims : List (Lean.Name × Prim) :=
  Prim.table (· == .arr .arr .swap) (fun r => some (swapPrim r.name false)) ++
  ugets.map (fun (n, ai, ii, u) => (n, ugetPrim n ai ii u)) ++
  usets.map (fun (n, ai, ii, vi, u) => (n, usetPrim n ai ii vi u))

def getBangPrim (n : Lean.Name) : Prim := fun _ args => do
  let [_, dflt, a, i] := args | bug s!"{n}: arity"
  let xs ← elems a
  match smallIdx i xs.size with
  | some k => return xs[k]!
  | none => panicEv "index out of bounds"; return dflt

def keptKind (a : Val) (keep : Bool) (xs : Array Val) : M Val := do
  match keep, ← getObj a with
  | true, .sarr e _ => alloc (.sarr e xs)
  | _, _ => alloc (.arr xs)

def pushAt (n : Lean.Name) (ai xi : Nat) (keep : Bool) : Prim := fun _ args => do
  let (some a, some x) := (args[ai]?, args[xi]?) | bug s!"{n}: arity"
  keptKind a keep ((← elems a).push x)

def sizeAt (n : Lean.Name) (ai : Nat) (usize : Bool) : Prim := fun _ args => do
  let some a := args[ai]? | bug s!"{n}: arity"
  let k := (← elems a).size
  return if usize then .int k.toUInt64 else .box k

def setBangAt (n : Lean.Name) (ai ii vi : Nat) (panics keep : Bool) : Prim := fun _ args => do
  let (some a, some i, some v) := (args[ai]?, args[ii]?, args[vi]?) | bug s!"{n}: arity"
  let xs ← elems a
  match smallIdx i xs.size with
  | some k => keptKind a keep (xs.set! k v)
  | none =>
    if panics then panicEv "index out of bounds"
    return a

def arrModels : List (Lean.Name × Prim) :=
  Prim.table (· matches .arr _ .push | .arr _ .size | .arr _ .usize | .arr _ .set!) fun r => do
    let ai ← r.arg? .arr
    let lean := r.op matches .arr .arr _
    match r.op with
    | .arr _ .push => pure (r.name, pushAt r.name ai (← r.arg? .val) !lean)
    | .arr _ .set! => pure (r.name, setBangAt r.name ai (← r.arg? .idx) (← r.arg? .val) lean !lean)
    | .arr _ .usize => pure (r.name, sizeAt r.name ai true)
    | _ => pure (r.name, sizeAt r.name ai false)

def panicCorePrim : Prim := fun _ args => do
  let [_, dflt, msg] := args | bug "panicCore: arity"
  let m ← match ← getObj msg with | .str s => pure s | _ => pure "?"
  panicEv m; return dflt

def mkEmptyPrim : Prim := fun _ _ => alloc (.arr #[])

def rtStr (v : Val) : M String := do
  let .str s ← getObj v | bug "HplRt.String: a string expected"
  return s

def rtWord : Val → M Nat
  | .int n => return n.toNat
  | _ => bug "HplRt.String: a word expected"

def rtStrPrims : List (Lean.Name × Prim) := [
  (`HplRt.String.size, fun _ args => do match args with | [s] => return .int (← rtStr s).utf8ByteSize.toUInt64 | _ => bug "size: arity"),
  (`HplRt.String.length, fun _ args => do match args with | [s] => return .int (← rtStr s).length.toUInt64 | _ => bug "length: arity"),
  (`HplRt.String.index, fun _ args => do
    let [s, p] := args | bug "index: arity"
    let (s, p) := (← rtStr s, ← natVal p)
    return .int (if p < s.utf8ByteSize then p else s.utf8ByteSize).toUInt64),
  (`HplRt.String.bound, fun _ args => do
    let [s, p] := args | bug "bound: arity"
    let (s, p) := (← rtStr s, ← natVal p)
    return .int (if p ≤ s.utf8ByteSize then p else s.utf8ByteSize + 1).toUInt64),
  (`HplRt.String.byte, fun _ args => do
    let (s, i) ← match args with | [s, i] | [s, i, _] => pure (s, i) | _ => bug "byte: arity"
    let (s, i) := (← rtStr s, ← rtWord i)
    unless i < s.utf8ByteSize do bug "HplRt.String.byte: an index past the end"
    return .int (s.toUTF8.get! i).toUInt64),
  (`HplRt.String.reserve, fun _ args => do
    let [s, n, extra] := args | bug "reserve: arity"
    let (n, extra) := (← rtWord n, ← rtWord extra)
    unless n ≤ extra do bug "HplRt.String.reserve: more room than the copy's extra"
    alloc (.str (← rtStr s))),
  (`HplRt.String.alloc, fun _ args => do match args with | [_] => alloc (.str "") | _ => bug "alloc: arity"),
  (`HplRt.String.pushByte, fun _ args => do
    let [s, b] := args | bug "pushByte: arity"
    let b ← rtWord b
    unless b < 0x80 do bug "HplRt.String.pushByte: a byte of 0x80 or more"
    alloc (.str ((← rtStr s).push (Char.ofNat b)))),
  (`HplRt.String.pushChar, fun _ args => do
    let [s, c] := args | bug "pushChar: arity"
    alloc (.str ((← rtStr s).push (← scalarChar (← rtWord c))))),
  (`HplRt.String.copy, fun _ args => do
    let [s, t, b, e, len] := args | bug "copy: arity"
    let t ← rtStr t
    let (b, e) := (← rtWord b, ← rtWord e)
    let piece := String.Pos.Raw.extract t ⟨b⟩ ⟨e⟩
    unless b ≤ e && e ≤ t.utf8ByteSize && piece.utf8ByteSize == e - b && piece.length == (← rtWord len) do
      bug "HplRt.String.copy: a range that is not whole characters of the source, or a wrong character count"
    alloc (.str ((← rtStr s) ++ piece)))]

def sarrReservePrim (e : Ty) : Prim := fun _ args => do
  let [a, _, _] := args | bug "HplRt reserve: arity"
  alloc (.sarr e (← elems a))

def sarrStorePrim (e : Ty) : Prim := fun _ args => do
  let [a, x] := args | bug "HplRt store: arity"
  alloc (.sarr e ((← elems a).push x))

def baCopyPrim : Prim := fun _ args => do
  let [d, s, so, o, l] := args | bug "HplRt.ByteArray.copy: arity"
  let ds ← elems d
  let ss ← elems s
  let (so, o, l) := (← rtWord so, ← rtWord o, ← rtWord l)
  unless o ≤ ds.size && so + l ≤ ss.size do bug "HplRt.ByteArray.copy: a range past the end of the source or the destination"
  alloc (.sarr .u8 (ds.extract 0 o ++ ss.extract so (so + l) ++ ds.extract (o + l) ds.size))

def natSizePrim : Prim := fun _ args => do
  let [n] := args | bug "HplRt.ByteArray.natSize: arity"
  let n ← natVal n
  if n < 2 ^ 64 then return .int n.toUInt64 else refuse "HplRt.ByteArray.natSize: a Nat of 2^64 or more (out of memory in Lean's runtime)"

def rtSarrPrims : List (Lean.Name × Prim) := [
  (`HplRt.ByteArray.reserve, sarrReservePrim .u8), (`HplRt.FloatArray.reserve, sarrReservePrim .f64),
  (`HplRt.ByteArray.store, sarrStorePrim .u8), (`HplRt.FloatArray.store, sarrStorePrim .f64),
  (`HplRt.ByteArray.copy, baCopyPrim), (`HplRt.ByteArray.natSize, natSizePrim)]

def handPrims : List (Lean.Name × Prim) := checkedPrims ++ rtStrPrims ++ rtSarrPrims ++
  Prim.table (· matches .arr .arr .get! | .arr .arr .getBor!) (fun r => some (r.name, getBangPrim r.name)) ++ [
  (`panicCore, panicCorePrim),
  (`IO.getStdout, fun _ args => do
    let [] := args | bug "IO.getStdout: arity"
    let none := (← get).consts[`IO.getStdout]? | return (← get).consts[`IO.getStdout]!
    let other (f : String) := alloc (.clo (`_hpl_oracle ++ f.toName) 1 #[]) true
    let s ← alloc (.ctor 0 #[← other "flush", ← other "read", ← other "write", ← other "getLine",
      ← alloc (.clo stdoutPutStr 2 #[]) true, ← other "isTty"] .empty) true
    modify fun st => { st with consts := st.consts.insert `IO.getStdout s }
    return s),
  (stdoutPutStr, fun _ args => do
    let [s, _] := args | bug "putStr: arity"
    let .str t ← getObj s | bug "putStr: String expected"
    modify fun st => { st with out := st.out ++ t }
    ioOk (.box 0)),
  (`IO.monoNanosNow, fun _ _ => return .box 0),
  (`IO.monoMsNow, fun _ _ => return .box 0)] ++
  Prim.table (· == .arr .arr .mkEmpty) (fun r => some (r.name, mkEmptyPrim)) ++ arrModels

def refPrims : List (Lean.Name × RawPrim) :=
  let cellOf (r : Val) : M (Nat × Val) := do
    let .ref a := r | bug "ref expected"
    let .mref v ← getObj r | bug "ref expected"
    return (a, v)
  [(`ST.Prim.mkRef, fun _ _ args => do
      let [_, _, v] := args | bug "mkRef: arity"
      alloc (.mref v)),
   (`ST.Prim.Ref.get, fun counted _ args => do
      let [_, _, r] := args | bug "Ref.get: arity"
      let (_, v) ← cellOf r
      if counted then incVal v
      return v),
   (`ST.Prim.Ref.swap, fun _ _ args => do
      let [_, _, r, v] := args | bug "Ref.swap: arity"
      let (a, old) ← cellOf r
      setObj a (.mref v)
      return old),
   (`ST.Prim.Ref.take, fun _ _ args => do
      let [_, _, r] := args | bug "Ref.take: arity"
      let (a, old) ← cellOf r
      setObj a (.mref (.box 0))
      return old),
   (`ST.Prim.Ref.put, fun counted _ args => do
      let [_, _, r, v] := args | bug "Ref.put: arity"
      let (a, old) ← cellOf r
      setObj a (.mref v)
      if counted then decVal old
      return .box 0),
   (`ST.Prim.Ref.ptrEq, fun _ _ args => do
      let [_, _, r, s] := args | bug "Ref.ptrEq: arity"
      let (a, _) ← cellOf r
      let (b, _) ← cellOf s
      return .int (if a == b then 1 else 0))]

def objVars (c : Code) : List Var := c.collect fun
  | .let x t _ _ _ => if t.lay == .obj then [x] else []
  | .jp _ ps _ _ _ => ps.filterMap (fun (x, t) => if t.lay == .obj then some x else none)
  | _ => catchall% []

def objShapes (d : Decl) : Decl :=
  let vs := (d.params.filterMap fun (x, t) => if t.lay == .obj then some x else none) ++ objVars d.body
  { d with shapes := d.shapes.filter (vs.contains ·.1) }

end Hpl.Oracle

namespace Hpl.Interp.Prims
open Hpl.Interp Hpl.Oracle

def handMap : Std.HashMap Lean.Name Prim := handPrims.foldl (fun m (n, p) => m.insert n p) {}

end Hpl.Interp.Prims
