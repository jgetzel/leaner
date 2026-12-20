module

public import Hpl.Sem.Interp
import Hpl.Spec.Oracle

public section

namespace Hpl.Oracle
open Interp
private def stdAddr : UInt64 := 8
private def streams : List (UInt64 × UInt64 × Lean.Name) := [(8, 32, `IO.getStdout)]
private def poolAddr : UInt64 := 64
private def codeBase : UInt64 := 0x100
private def rawAddr (n : Lean.Name) (v : Val) : M UInt64 := do
  let .int a := v | bug s!"{n}: an address expected"
  unless a % 8 == 0 && a != 0 do bug s!"{n}: address {a} is not a non-zero multiple of 8"
  return a
private def rawWord (n : Lean.Name) (v : Val) : M UInt64 := do
  let .int w := v | bug s!"{n}: a word expected"
  return w
private def streamAt (apply : Val → List Val → M Val) (addr : UInt64) : M Val := do
  let some (_, _, getStream) := streams.find? (·.2.1 == addr) | refuse s!"unknown stream address {addr}"
  let some stream := Prims.handMap[getStream]? | bug s!"missing stream model for {getStream}"
  stream apply []

private def consolePrims : List (Lean.Name × Prim) := [
  (`HplRt.Console.curStd, fun _ args => do
    let [] := args | bug "HplRt.Console.curStd: arity"
    return .int stdAddr),
  (`HplRt.Mem.ioLoadW, fun _ args => do
    let [.int a, .int off] := args | bug "HplRt.Mem.ioLoadW: two words expected"
    let some (addr, _) := if a == stdAddr then streams.lookup off else none
      | refuse s!"HplRt.Mem.ioLoadW: unknown location {a}+{off}"
    return .int addr),
  (`HplRt.Mem.ioInc, fun apply args => do
    let [.int a] := args | bug "HplRt.Mem.ioInc: an address expected"
    incVal (← streamAt apply a)
    return .int 0),
  (`HplRt.Console.asStream, fun apply args => do
    let [.int a] := args | bug "HplRt.Console.asStream: an address expected"
    streamAt apply a)]

def rtRawPrims : List (Lean.Name × RawPrim) := [
  (`HplRt.Raw.load, fun _ _ args => do
    let [a] := args | bug "HplRt.Raw.load: arity"
    let a ← rawAddr `HplRt.Raw.load a
    return .int ((← get).words.getD a 0)),
  (`HplRt.Raw.store, fun _ _ args => do
    let [a, v] := args | bug "HplRt.Raw.store: arity"
    let a ← rawAddr `HplRt.Raw.store a
    let v ← rawWord `HplRt.Raw.store v
    modify fun st => { st with words := st.words.insert a v }
    return .int 0),
  (`HplRt.Raw.cas, fun _ _ args => do
    let [a, e, n] := args | bug "HplRt.Raw.cas: arity"
    let a ← rawAddr `HplRt.Raw.cas a
    let (e, n) := (← rawWord `HplRt.Raw.cas e, ← rawWord `HplRt.Raw.cas n)
    if (← get).words.getD a 0 != e then return .int 0
    modify fun st => { st with words := st.words.insert a n }
    return .int 1),
  (`HplRt.Raw.call, fun _ call args => do
    let [f, x] := args | bug "HplRt.Raw.call: arity"
    let f ← rawWord `HplRt.Raw.call f
    let i := (f - codeBase) / 8
    unless f ≥ codeBase && (f - codeBase) % 8 == 0 do bug s!"HplRt.Raw.call: {f} is not a code address"
    let some fn := (← get).codes[i.toNat]? | bug s!"HplRt.Raw.call: {f} is not a code address"
    let x ← rawWord `HplRt.Raw.call x
    let _ ← call fn [.int x]
    return .int 0)]

def rtPrims (threads : Nat) : List (Lean.Name × Prim) := consolePrims ++ [
  (`HplRt.Raw.codeOf, fun _ args => do
    let [c] := args | bug "HplRt.Raw.codeOf: arity"
    let .clo fn _ fixed ← getObj c | bug "HplRt.Raw.codeOf: a closure expected"
    unless fixed.isEmpty do refuse "HplRt.Raw.codeOf: a closure with captured values has no code address"
    let i := (← get).codes.size
    modify fun st => { st with codes := st.codes.push fn }
    return .int (codeBase + 8 * i.toUInt64)),
  (`HplRt.Par.thrLimit, fun _ args => do
    let [] := args | bug "HplRt.Par.thrLimit: arity"
    return .int (max 1 threads).toUInt64),
  (`HplRt.Par.thrMore, fun _ _ => return .int 0),
  (`HplRt.Par.thrStays, fun _ _ => return .int 0),
  (`HplRt.Par.thrPark, fun _ _ => bug "HplRt.Par.thrPark: a thread parks, and the model has no other thread to wake it"),
  (`HplRt.Par.thrUnpark, fun _ _ => return .int 0),
  (`HplRt.Par.pool, fun _ args => do
    let [] := args | bug "HplRt.Par.pool: arity"
    return .int poolAddr)]
end Hpl.Oracle
namespace Hpl.Interp.Prims
open Hpl.Interp Hpl.Oracle
def rawMap : Std.HashMap Lean.Name RawPrim := refPrims.foldl (fun m (n, p) => m.insert n p) {}
end Hpl.Interp.Prims
