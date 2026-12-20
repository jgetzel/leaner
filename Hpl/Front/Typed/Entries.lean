module

public import Hpl.Front.Typed.Emit
import Hpl.Front.IR.ClosureAbi
import Hpl.Front.Import.Ty
import Lean.Compiler.NameMangling

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

inductive ClosureProvider where
  | internal (wrapper : Bool)
  | exported (wrapper : Bool)
  | imported (wrapper : Bool)

structure ClosureEntry where
  provider : ClosureProvider
  symbol : String
  arity : Nat

structure ClosureEntries where
  internal : NameSet
  symbols : Std.HashMap Name String
  entries : Std.HashMap Name (Except String ClosureEntry)
  boxed : List (Name × String)

def ClosureEntries.symOf (entries : ClosureEntries) (n : Name) : Except String String := do
  let some s := entries.symbols[n]? | throw s!"missing symbol for `{n}`"
  if s.isEmpty then throw s!"empty symbol for `{n}`"
  return s

def ClosureEntries.resolve (entries : ClosureEntries) (k : ClosureKey) : Except String String := do
  let some result := entries.entries[k.name]? | throw s!"missing closure entry for `{k.name}`"
  let e ← result
  unless k.residual.arity > 0 && k.fixed.size + k.residual.arity == e.arity do
    throw s!"inconsistent closure arity for `{k.name}`"
  if e.symbol.isEmpty then throw s!"empty closure symbol for `{k.name}`"
  return e.symbol

namespace ClosureEntry

private def borrows (cfg : Emit.Config) (sig : Signature) : Except String (Array Bool) := do
  let some c := cfg.contracts[sig.name]? | return sig.params.map (·.borrow)
  unless c.params.size == sig.params.size do throw s!"inconsistent parameter contracts for `{sig.name}`"
  return c.params.map (·.borrow)

private def worker (cfg : Emit.Config) (sig : Signature) (sym : String) : Except String ClosureEntry := do
  let n := sig.name
  let arity := sig.params.size
  let scalar (v : View) : Except String Bool := do
    let t ← cfg.facts.physical v.storage
    unless t == .obj || t.isScalar do throw s!"unboxable closure entry of `{n}` at {t.show}"
    return t.isScalar
  let mut special := false
  for p in sig.params, borrow in ← borrows cfg sig do
    let word ← scalar p.view
    special := special || p.role == .void || borrow || word
  let wrapper := boxedEntry arity (← scalar sig.result) special
  let symbol := "hpl_" ++ sym ++ (if wrapper then "___boxed" else "")
  return ⟨.internal wrapper, symbol, arity⟩

def checkBoxed (sig boxed : Compiler.LCNF.Signature .impure) : Except String Unit := do
  let n := sig.name
  let box := ImpureType.Lean.Expr.boxed
  unless boxed.name == mkBoxedName n && boxed.params.size == sig.params.size && boxed.type == box sig.type do
    throw s!"inconsistent boxed ABI for `{n}`"
  for p in sig.params, q in boxed.params, i in [:sig.params.size] do
    unless q.type == box p.type && !q.borrow do throw s!"inconsistent boxed argument {i} of `{n}`"

private def lean (cfg : Emit.Config) (sig : Signature) (abi : AbiEntry) (body : Bool) :
    Except String ClosureEntry := do
  let n := sig.name
  if abi.attrs.cffi.isSome || abi.attrs.closedTerm then throw s!"unsupported closure entry of `{n}`"
  let some imp := if body then abi.impureSig? <|> abi.publicSig? else abi.publicSig?
    | throw s!"missing visible ABI for closure `{n}`"
  let arity := sig.params.size
  unless imp.name == n && imp.params.size == arity do throw s!"inconsistent ABI for closure `{n}`"
  if body then
    for p in sig.params, q in imp.params, borrow in ← borrows cfg sig, i in [:arity] do
      if p.role != .void && borrow != q.borrow then throw s!"inconsistent closure borrow at argument {i} of `{n}`"
  let mut special := abi.attrs.isExtern
  for p in sig.params, q in imp.params, i in [:arity] do
    if p.role == .void && q.type == ImpureType.void then
      special := true
      continue
    let some t := Import.ofImpure? q.type | throw s!"unknown closure argument {i} of `{n}`"
    unless p.role != .void && t.sameRep (← cfg.facts.physical p.view.storage) &&
        (q.type != ImpureType.erased || p.role != .value) do
      throw s!"inconsistent closure argument {i} of `{n}`"
    special := special || q.borrow || t.isScalar
  let some ret := Emit.resultLayout? sig.result imp.type | throw s!"invalid closure result of `{n}`"
  unless ret.sameRep (← cfg.facts.physical sig.result.storage) do throw s!"inconsistent closure result of `{n}`"
  let wrapper := boxedEntry arity ret.isScalar special
  let symbol := if wrapper then abi.boxedSymbol else abi.symbol
  if body then return ⟨.exported wrapper, symbol, arity⟩
  if abi.attrs.isLocal then throw s!"missing local closure provider for `{n}`"
  if wrapper then
    let some boxed := abi.publicBoxed? | throw s!"missing public boxed entry for `{n}`"
    checkBoxed imp boxed
  return ⟨.imported wrapper, symbol, arity⟩

end ClosureEntry

def LiftedProgram.closureEntries (p : LiftedProgram) (cfg : Emit.Config) : ClosureEntries := Id.run do
  let internal := p.internalWorkers
  let mut symbols := {}
  let mut entries := {}
  let mut boxed := []
  let suffix := "___hpl_in_" ++ p.input.base.moduleName.mangle ""
  for (n, sig) in p.signatures do
    let body := p.bodies.contains n
    let abi? := p.input.abi[n]?
    let worker := internal.contains n
    let sym := if worker then n.mangle p.input.pkgPrefix ++ suffix else (abi?.map (·.symbol)).getD ""
    if !sym.isEmpty then symbols := symbols.insert n sym
    if sig.params.isEmpty then continue
    let result := if worker then ClosureEntry.worker cfg sig sym
      else match abi? with
        | some abi => ClosureEntry.lean cfg sig abi body
        | none => .error s!"missing closure provider for `{n}`"
    entries := entries.insert n result
    if let .ok ⟨.exported true, symbol, _⟩ := result then boxed := (n, symbol) :: boxed
  return { internal, symbols, entries, boxed := boxed.mergeSort fun a b => a.1.quickLt b.1 }

end Hpl.Typed
