import Leaner.Annot.Expect
import Hpl.Front.Import.Code
import Lean.Compiler.LCNF.PhaseExt

open Lean Compiler.LCNF Hpl.Import

@[noinline, expect elab] def chooseAction {α : Type} (act : CoreM α) (fallback : α) (enable : Bool) : CoreM α :=
  if enable then act else pure fallback

@[noinline] def mapAction (xs : Array String) (enable : Bool) : CoreM (Array UInt32) :=
  chooseAction (xs.mapM fun (s : String) => do
    Lean.logInfo s
    pure s.length.toUInt32) #[] enable

#eval show CoreM Unit from do
  let ms ← localMonos
  let some m := ms.find? (·.name == `mapAction) | throwError "missing map caller"
  let batch := (← Hpl.MapLoop.keyTypes ms).getD m.name {}
  let single ← Hpl.MapLoop.standaloneKeys m monoDecl?
  let mut tables : ImportTables := {}
  for keys in [batch, single] do
    let ((decl, _, _), t) ← importDecl { cx := ImportCx.ofEnv {} (← getEnv) } tables m (types := keys)
    tables := t
    let mut seen := false
    for (_, t, _, e) in decl.body.letList do
      let .pap g _ n args := e | continue
      let some loop := ms.find? (·.name == g) | throwError "missing loop"
      let ds ← (loop.params.toList.drop args.length).mapM fun p => runtimeKey p.type
      let ret := Hpl.Ty.Lean.app ``EST.Out [] [.const ``Lean.Exception, .anyTy, .app ``Array [] [.u32Ty]]
      let expected := Hpl.Ty.Lean.arrows ds ret
      unless n == loop.params.size && ds.length == 3 && t.key == expected do
        throwError "wrong map closure type {t.key}, expected {expected}"
      seen := true
    unless seen do throwError "missing partial application of map loop"
