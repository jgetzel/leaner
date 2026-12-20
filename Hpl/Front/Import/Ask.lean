module

public import Lean.Compiler.LCNF.ToImpureType
public import Lean.Compiler.LCNF.PhaseExt
public import Hpl.Front.NameAttrs
public import Hpl.Base.Fail
public import Hpl.Front.Import.Ty
import Hpl.Front.CSym
import Lean.Compiler.LCNF.MonoTypes
import Lean.Compiler.LCNF.BaseTypes
import Lean.Compiler.IR.CompilerM
import Lean.Meta.Offset
import Lean.Runtime

public section

open Lean Compiler.LCNF

namespace Hpl.Import

inductive Err where
  | ex (e : Exception)
  | fail (f : Hpl.Fail)
  | cannot (fn : String) (msg : MessageData)
  | msg (m : MessageData)

instance : Inhabited Err := ⟨.msg .nil⟩

def Err.throw {α : Type} : Err → CoreM α
  | .ex e => throwThe Exception e
  | .fail f => Hpl.Fail.throw f
  | .msg m => throwError m
  | .cannot fn why => do
    let pre := s!"leaner: cannot compile `{fn}`: "
    let s ← (← addMessageContext m!"{pre}{why}").toString
    Hpl.Fail.throw (.cannot fn (s.drop pre.length).toString)

def Err.exception (e : Err) : CoreM Exception := do
  try e.throw catch ex => pure ex

initialize logicalLibExt : EnvExtension NameSet ← registerEnvExtension (pure {})

def addLogicalLib (env : Environment) (n : Name) : Environment := logicalLibExt.modifyState env (·.insert n)

def isLocal (env : Environment) (n : Name) : Bool := (env.getModuleIdxFor? n).isNone && !(logicalLibExt.getState env).contains n

initialize privateEnvExt : EnvExtension (Option Environment) ← registerEnvExtension (pure none)

def privateEnv : CoreM Environment := do
  let some e := privateEnvExt.getState (← getEnv)
    | throwError "leaner: internal: missing private imports"
  return e

def moduleEnv : CoreM Environment := do
  let env ← getEnv
  if env.header.isModule then privateEnv else pure env

inductive Ask (α : Type) where
  | done (a : α)
  | const (n : Name) (k : Option ConstantInfo → Ask α)
  | attrs (n : Name) (k : NameAttrs → Ask α)
  | mono (priv : Bool) (n : Name) (k : Except Exception (Option (Decl .pure)) → Ask α)
  | base (priv : Bool) (n : Name) (k : Except Exception (Option (Decl .pure)) → Ask α)
  | baseType (n : Name) (k : Except Exception (List Name × Expr) → Ask α)
  | monoType (n : Name) (k : Except Exception Expr → Ask α)
  | trivial (impure : Bool) (c : Name) (k : Except Exception (Option TrivialStructureInfo) → Ask α)
  | impureType (t : Expr) (k : Except Exception Expr → Ask α)
  | monoOf (t : Expr) (k : Except Exception Expr → Ask α)
  | nameImpure (c : Name) (k : Except Exception Expr → Ask α)
  | ctor (c : Name) (k : Except Exception CtorLayout → Ask α)
  | lcnf (f : Expr) (k : Except Exception Expr → Ask α)
  | whnf (t : Expr) (k : Except Exception Expr → Ask α)
  | evalNat (e : Expr) (k : Except Exception (Option Nat) → Ask α)
  | telescope (f : Name) (k : Except Exception (List (Name × Expr) × Expr) → Ask α)
  | pp (e : Expr) (k : Except Exception String → Ask α)
  | localM (n : Name) (k : Except Exception Bool → Ask α)
  | stem (n : Name) (k : Except Exception String → Ask α)
  | sig (n : Name) (k : Except Exception (Option (Signature .impure)) → Ask α)
  | localImpure (n : Name) (k : Except Exception (Option (Array (Param .impure) × Expr)) → Ask α)
  | inEnv (n : Name) (k : Except Exception Bool → Ask α)
  | gather (f : Layout.Facts) (q : Layout.Query) (k : Except Exception Layout.Facts → Ask α)
  | cStruct (n : Name) (k : Except Exception Ty → Ask α)
  | fresh (n : Name) (k : Name → Ask α)
  | exportImpl (sym : String) (k : Option Name → Ask α)
  | outOf (f : Name) (k : Option Name → Ask α)

structure Ext where
  gather : Layout.Facts → Layout.Query → CoreM Layout.Facts
  cStruct : Name → CoreM (Except Exception Ty)
  fresh : Name → CoreM Name
  exportImpl : String → Option Name
  outOf : Name → Option Name

def Ext.none : Ext where
  gather _ _ := throwError "leaner: internal: layout facts asked outside an import"
  cStruct _ := throwError "leaner: internal: a C structure asked outside an import"
  fresh _ := throwError "leaner: internal: a fresh name asked outside an import"
  exportImpl _ := Option.none
  outOf _ := Option.none

initialize runtimeAliases : CacheExtension Lean.Expr Lean.Expr ← CacheExtension.register

namespace Ask

def bind {α β : Type} : Ask α → (α → Ask β) → Ask β
  | .done a, g => g a
  | .const n k, g => .const n fun r => (k r).bind g
  | .attrs n k, g => .attrs n fun r => (k r).bind g
  | .mono p n k, g => .mono p n fun r => (k r).bind g
  | .base p n k, g => .base p n fun r => (k r).bind g
  | .baseType n k, g => .baseType n fun r => (k r).bind g
  | .monoType n k, g => .monoType n fun r => (k r).bind g
  | .trivial i c k, g => .trivial i c fun r => (k r).bind g
  | .impureType t k, g => .impureType t fun r => (k r).bind g
  | .monoOf t k, g => .monoOf t fun r => (k r).bind g
  | .nameImpure c k, g => .nameImpure c fun r => (k r).bind g
  | .ctor c k, g => .ctor c fun r => (k r).bind g
  | .lcnf f k, g => .lcnf f fun r => (k r).bind g
  | .whnf t k, g => .whnf t fun r => (k r).bind g
  | .evalNat e k, g => .evalNat e fun r => (k r).bind g
  | .telescope f k, g => .telescope f fun r => (k r).bind g
  | .pp e k, g => .pp e fun r => (k r).bind g
  | .localM n k, g => .localM n fun r => (k r).bind g
  | .stem n k, g => .stem n fun r => (k r).bind g
  | .sig n k, g => .sig n fun r => (k r).bind g
  | .localImpure n k, g => .localImpure n fun r => (k r).bind g
  | .inEnv n k, g => .inEnv n fun r => (k r).bind g
  | .gather f q k, g => .gather f q fun r => (k r).bind g
  | .cStruct n k, g => .cStruct n fun r => (k r).bind g
  | .fresh n k, g => .fresh n fun r => (k r).bind g
  | .exportImpl s k, g => .exportImpl s fun r => (k r).bind g
  | .outOf f k, g => .outOf f fun r => (k r).bind g

instance : Monad Ask where
  pure := .done
  bind := Ask.bind

instance : MonadFinally Ask where
  tryFinally' x h := do
    let a ← x
    let b ← h (some a)
    return (a, b)

def attempt {α : Type} (x : CoreM α) : CoreM (Except Exception α) := do
  try return .ok (← x) catch e => return .error e

def envOf (priv : Bool) : CoreM Environment := if priv then moduleEnv else getEnv

def lcnfOf (f : Expr) : CoreM Expr := do
  match ← runtimeAliases.find? f with
  | some h => pure h
  | none => do
    let h ← Meta.MetaM.run' <| toLCNFType f
    runtimeAliases.insert f h
    pure h

def baseTypeRaw (n : Name) : CoreM (List Name × Expr) := do
  let info ← getConstInfo n
  let t ← getOtherDeclBaseType n (info.levelParams.map Level.param)
  return (info.levelParams, t)

def telescopeOf (f : Name) : CoreM (List (Name × Expr) × Expr) := do
  Meta.MetaM.run' <| Meta.forallTelescope (← getConstInfo f).type fun xs r => do
    return (← xs.toList.mapM fun x => do let d ← x.fvarId!.getDecl; return (d.userName.eraseMacroScopes, d.type.consumeMData), r.consumeMData)

def inEnvOf (f : Name) : CoreM Bool := do
  let env ← getEnv
  let penv ← moduleEnv
  return (env.find? f).isSome || (IR.findEnvDecl env f).isSome || (Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt f).isSome ||
    (penv.find? f).isSome || (IR.findEnvDecl penv f).isSome || (Compiler.LCNF.getDeclCore? penv Compiler.LCNF.monoExt f).isSome

def sigOf (g : Name) : CoreM (Option (Signature .impure)) := do
  if let some s ← getImpureSignature? g then return some s
  let env ← getEnv
  if !env.header.isModule then return none
  return Compiler.LCNF.getSigCore? (← privateEnv) Compiler.LCNF.impureSigExt g

def localMOf (n : Name) : CoreM Bool := do
  let env ← getEnv
  if !Import.isLocal env n then return false
  if !env.header.isModule then return true
  return Import.isLocal (← privateEnv) n

private def withDeclEnv {α : Type} (n : Name) (x : CoreM α) : CoreM α := do
  let env ← getEnv
  if !env.header.isModule || env.contains n then return ← x
  let priv ← privateEnv
  if priv.isImportedConst n then withEnv priv x else x

def run {α : Type} (h : Ext) : Ask α → CoreM α
  | .done a => pure a
  | .const n k => do run h (k ((← getEnv).find? n))
  | .attrs n k => do
    let attrs ← withDeclEnv n do
      let env ← getEnv
      return NameAttrs.of env n (isLocal env n)
    run h (k attrs)
  | .mono p n k => do run h (k (← attempt (return Compiler.LCNF.getDeclCore? (← envOf p) Compiler.LCNF.monoExt n)))
  | .base p n k => do run h (k (← attempt (if p then do withEnv (← moduleEnv) (getBaseDecl? n) else getBaseDecl? n)))
  | .baseType n k => do run h (k (← attempt (withDeclEnv n (baseTypeRaw n))))
  | .monoType n k => do run h (k (← attempt (withDeclEnv n (getOtherDeclMonoType n))))
  | .trivial i c k => do run h (k (← attempt (if i then hasTrivialImpureStructure? c else hasTrivialStructure? c)))
  | .impureType t k => do run h (k (← attempt (toImpureType t)))
  | .monoOf t k => do run h (k (← attempt (toMonoType t)))
  | .nameImpure c k => do run h (k (← attempt (nameToImpureType c)))
  | .ctor c k => do run h (k (← attempt (getCtorLayout c)))
  | .lcnf f k => do run h (k (← attempt (lcnfOf f)))
  | .whnf t k => do run h (k (← attempt (Meta.MetaM.run' (Meta.whnf t))))
  | .evalNat e k => do run h (k (← attempt (Meta.MetaM.run' (Meta.evalNat e))))
  | .telescope f k => do run h (k (← attempt (telescopeOf f)))
  | .pp e k => do run h (k (← attempt (return (← (Meta.ppExpr e).run').pretty 100000)))
  | .localM n k => do run h (k (← attempt (localMOf n)))
  | .stem n k => do run h (k (← attempt (return CSym.stem (← getEnv) (← moduleEnv) n)))
  | .sig n k => do run h (k (← attempt (sigOf n)))
  | .localImpure n k => do run h (k (← attempt (return (← getLocalImpureDecl? n).map fun d => (d.params, d.type))))
  | .inEnv n k => do run h (k (← attempt (inEnvOf n)))
  | .gather f q k => do run h (k (← attempt (h.gather f q)))
  | .cStruct n k => do run h (k (← h.cStruct n))
  | .fresh n k => do run h (k (← h.fresh n))
  | .exportImpl s k => run h (k (h.exportImpl s))
  | .outOf f k => run h (k (h.outOf f))

end Ask

abbrev LeanM := ExceptT Err Ask

def LeanM.run {α : Type} (x : LeanM α) (h : Ext := .none) : CoreM α := do
  match ← Ask.run h (ExceptT.run x) with
  | .ok a => pure a
  | .error e => e.throw

instance : MonadLift LeanM CoreM := ⟨fun x => LeanM.run x⟩

instance {σ : Type} : MonadLift LeanM (ExceptT Err (StateT σ Ask)) := ⟨fun x => ExceptT.mk (StateT.lift (ExceptT.run x))⟩

def throwMsg {α : Type} {m : Type → Type} [MonadExcept Err m] (msg : MessageData) : m α := throw (.msg msg)

def rethrow {α : Type} : Except Exception α → LeanM α
  | .ok a => pure a
  | .error e => throw (.ex e)

def constOf? (n : Name) : LeanM (Option ConstantInfo) := liftM (Ask.const n .done)

def attrsOf (n : Name) : LeanM NameAttrs := liftM (Ask.attrs n .done)

def monoPub? (n : Name) : LeanM (Option (Decl .pure)) := do rethrow (← liftM (Ask.mono false n .done))

def monoPriv? (n : Name) : LeanM (Option (Decl .pure)) := do rethrow (← liftM (Ask.mono true n .done))

def baseOf? (n : Name) (priv : Bool := false) : LeanM (Option (Decl .pure)) := do rethrow (← liftM (Ask.base priv n .done))

def baseTypeOf (n : Name) (us : List Level) : LeanM Expr := do
  let (ps, t) ← rethrow (← liftM (Ask.baseType n .done))
  return t.instantiateLevelParamsNoCache ps us

def monoTypeOf (n : Name) : LeanM Expr := do rethrow (← liftM (Ask.monoType n .done))

def trivialImpure? (c : Name) : LeanM (Option TrivialStructureInfo) := do rethrow (← liftM (Ask.trivial true c .done))

def trivialOf? (c : Name) : LeanM (Option TrivialStructureInfo) := do rethrow (← liftM (Ask.trivial false c .done))

def impureTypeOf (t : Expr) : LeanM Expr := do rethrow (← liftM (Ask.impureType t .done))

def monoOfType (t : Expr) : LeanM Expr := do rethrow (← liftM (Ask.monoOf t .done))

def nameImpure (c : Name) : LeanM Expr := do rethrow (← liftM (Ask.nameImpure c .done))

def ctorLayoutRaw (c : Name) : LeanM CtorLayout := do rethrow (← liftM (Ask.ctor c .done))

def lcnfTypeOf (f : Expr) : LeanM Expr := do rethrow (← liftM (Ask.lcnf f .done))

def whnfOf (t : Expr) : LeanM Expr := do rethrow (← liftM (Ask.whnf t .done))

def evalNat? (e : Expr) : LeanM (Option Nat) := do rethrow (← liftM (Ask.evalNat e .done))

def telescopeOf (f : Name) : LeanM (List (Name × Expr) × Expr) := do rethrow (← liftM (Ask.telescope f .done))

def ppText (e : Expr) : LeanM String := do rethrow (← liftM (Ask.pp e .done))

def isLocalM (n : Name) : LeanM Bool := do rethrow (← liftM (Ask.localM n .done))

def stemOf (n : Name) : LeanM String := do rethrow (← liftM (Ask.stem n .done))

def impureSig? (n : Name) : LeanM (Option (Signature .impure)) := do rethrow (← liftM (Ask.sig n .done))

def localImpure? (n : Name) : LeanM (Option (Array (Param .impure) × Expr)) := do rethrow (← liftM (Ask.localImpure n .done))

def inEnv (n : Name) : LeanM Bool := do rethrow (← liftM (Ask.inEnv n .done))

def gatherLayout (f : Layout.Facts) (q : Layout.Query) : LeanM Layout.Facts := do rethrow (← liftM (Ask.gather f q .done))

def cStructOf (n : Name) : LeanM Ty := do rethrow (← liftM (Ask.cStruct n .done))

def freshName (n : Name) : LeanM Name := liftM (Ask.fresh n .done)

def exportImpl? (sym : String) : LeanM (Option Name) := liftM (Ask.exportImpl sym .done)

def outOf? (f : Name) : LeanM (Option Name) := liftM (Ask.outOf f .done)

def instForall (type : Expr) (ps : Array Expr) : LeanM Expr :=
  go 0 type
where
  go (i : Nat) (type : Expr) : LeanM Expr :=
    if h : i < ps.size then
      if let .forallE _ _ b _ := type.headBeta then
        go (i+1) (b.instantiate1 ps[i])
      else
        throwMsg "invalid instantiateForall, too many parameters"
    else
      return type
  termination_by ps.size - i

def implCellsF (iv : InductiveVal) : LeanM Bool :=
  iv.ctors.anyM fun c => return (← attrsOf c).implementedBy.isSome


def ctorLayout (c : Name) : LeanM CtorLayout := do
  let l ← ctorLayoutRaw c
  if l.fieldInfo.any (·.spillDepth > 0) then
    throwMsg m!"constructor `{c}` has more than {maxCtorNumObjs} object fields, which Lean keeps in spill objects: hpl does not lay out spill objects"
  return l

partial def impure? (t : Lean.Expr) : LeanM (Option Lean.Expr) := do
  match t with
  | .mdata _ b => impure? b
  | .forallE .. => some <$> impureTypeOf t
  | .const .. | .app .. =>
    let .const c _ := t.getAppFn | return none
    let some info ← trivialImpure? c | some <$> impureTypeOf t
    let ctorType ← baseTypeOf info.ctorName []
    let some ft := (getParamTypes (← instForall ctorType t.getAppArgs[*...info.numParams]))[info.fieldIdx]? | return none
    impure? (← monoOfType ft)
  | _ => return none

def tyOf? (t : Lean.Expr) : LeanM (Option Ty) := do
  if t matches .const ``Bool [] then return some .bool
  try return (← impure? t).bind ofImpure? catch _ => return none

end Hpl.Import
