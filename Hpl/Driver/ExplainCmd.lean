module

public meta import Hpl.Driver.Driver.Stages
public meta import Hpl.Driver.EditorHints
public meta import Hpl.Driver.Explain
public meta import Hpl.Driver.Mid
import Hpl.Pass.PassTypes
import Hpl.Pass.Unique
import Lean.Exception
public meta import Hpl.Driver.Typed.Mid
public meta import Lean.Compiler.LCNF.Main
meta import Hpl.Front.Import.Ask
public meta import Hpl.Driver.Driver.Diag
public meta import Hpl.Driver.Driver.Source
public meta import Hpl.Pass.Report

public section

open Lean Elab Command

public meta section

register_option hpl.explain.json : Bool := { defValue := false, descr := "#hpl_explain prints JSON lines" }

private def withSourceImports (x : CoreM α) : CoreM α := withoutModifyingEnv do
  let env ← getEnv
  if env.header.isModule && (Hpl.Import.privateEnvExt.getState env).isNone then
    let imports ← importModules env.header.imports {} (loadExts := false) (level := .private)
    setEnv (Hpl.Import.privateEnvExt.setState env (some imports))
  for (n, _) in Compiler.LCNF.postponedCompileDeclsExt.getState env do
    Compiler.LCNF.resumeCompilation n {}
  x

end

elab "#hpl_explain " ids:ident+ : command => do
  let mut roots : Array Name := #[]
  for i in ids do roots := roots.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i)
  let opts ← getOptions
  let json := hpl.explain.json.get opts
  let file ← getFileName
  let front ← match Hpl.Options.FrontCfg.ofOptions opts with
    | .ok front => pure front
    | .error e => throwError e
  let out : Hpl.Options.OutOpts := { explain := true, diag := (file, false) }
  let r ← try
      pure (Except.ok (← liftCoreM <| withSourceImports do
        let batch ← Hpl.Typed.gatherSource ⟨← getEnv, ← Hpl.Import.moduleEnv⟩ front roots out
        let p0 := batch.front.p0
        match ← batch.runPasses with
        | .error e => pure (Except.error e)
        | .ok ran =>
          let some ures := ran.checks.unique | throwError "leaner: the uniqueness checker did not run"
          let scope : Option NameSet := (Hpl.Report.scopeOf p0 roots).map (·.foldl (·.insert ·) {})
          let names := (ures.facts.map (·.fn) ++ ran.prog.decls.map (·.name)).toArray
          let ranges ← Hpl.Driver.readPositions names
          pure (Except.ok (ures, Hpl.Explain.renderWith (ranges.position file) ures ran.prog json (Hpl.Report.inScope scope)))))
    catch e => pure (Except.error e)
  match r with
  | .error e =>
    let some f := Hpl.Fail.of? e | throw e
    throwError (← liftCoreM <| Hpl.Driver.renderRefused file false #[(f.fnName, f)])
  | .ok (.error e) =>
    let ds := match e.msg with | .diags ds .. => ds.toArray | _ => #[]
    discard <| liftCoreM <| Hpl.EditorHints.fixes (← getRef) ds
    liftCoreM (e.throw out.diag)
  | .ok (.ok (ures, lines)) =>
    discard <| liftCoreM <| Hpl.EditorHints.inlay ures
    logInfo (String.intercalate "\n" lines.toList)
