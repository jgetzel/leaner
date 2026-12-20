module

public import Hpl.Base.Options
import Hpl.Back.LeanSide
import Hpl.Spec.Lib
import Lean.Compiler.ExternAttr
import Hpl.Driver.Driver.Diag
import Hpl.Driver.Driver.Source
public import Hpl.Base.Io
import Hpl.Front.IRUtil
public import Hpl.Pass.PassM
public import Lean.CoreM
public import Hpl.Driver.Driver.Facts
public import Hpl.Front.Import.Program
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

def outputWrites (outs : Array Mid.Out) : Hpl.Io.Writes :=
  outs.filterMap fun
    | .file path text append => some (path, if append then .append text.toUTF8 else .put text.toUTF8)
    | _ => none

def printOut (tick : String → CoreM Unit) : Mid.Out → CoreM Unit
  | .line e s => if e then Hpl.Io.eline s else IO.println s
  | .diag e pre file json d ctx src str => do
    let unname := (src.map (·.unname)).getD id
    let ranges ← readPositions #[unname d.fn]
    let l := pre ++ renderDiag file json (ranges.position file ∘ unname) (← resolveDiag d) ctx
    let l := (str.map (·.str l)).getD l
    if e then Hpl.Io.eline l else IO.println l
  | .file .. => pure ()
  | .tick phase => tick phase

def renderMsg (diag : String × Bool) (msg : Mid.Msg) (hide : Option Fresh.Hide) : CoreM String := do
  let s ← match msg with
    | .text s => pure s
    | .fail f => return ← renderFailure diag ((hide.map fun h => f.mapStr h.str).getD f)
    | .retry _ => pure Pipeline.retryText
    | .diags ds ctx tail => do
      let lines ← renderDiags diag.1 diag.2 ((hide.map (·.unname)).getD id) ds ctx
      pure ("\n".intercalate lines ++ tail)
  return (hide.map (·.str s)).getD s

def _root_.Hpl.Mid.Err.throw {α} (diag : String × Bool) (e : Mid.Err) : CoreM α := do
  throwError (← renderMsg diag e.msg e.hide)

def bakeInputs (lib : LibTable) (inp : Import.ImportIn) (p0 : Program) (pre : Pre) : CoreM Pre := do
  let env ← getEnv
  let (exts, prims, roots) := ConstEval.bakeRoots lib (fun n => (env.getModuleIdxFor? n).isNone && isExtern env n) p0 pre.helperExts
  let pre := { pre with bake := true, bakeAux := [], bakeExts := [], bakeWhy := [] }
  if roots.isEmpty then return pre
  let inp := { inp with cx := inp.cx.withCfg ({ · with sum := false }) }
  try
    let (aux, es, _, why, _) ← Oracle.leanSide lib {} exts roots prims Goals.rawTab inp { layout := { memo := some {} } } (closures := true)
    let bakeAux := (aux.toArray.map (·.2)).qsort (fun a b => Name.quickLt a.name b.name) |>.toList
    let bakeExts := (es.toArray.filter (!exts.contains ·.1) |>.map (·.2)).qsort (fun a b => Name.quickLt a.name b.name) |>.toList
    let bakeWhy := (why.toArray.qsort fun a b => Name.quickLt a.1 b.1).toList
    return { pre with bakeAux, bakeExts, bakeWhy }
  catch ex =>
    let why := s!"constant import failed: {(← ex.toMessageData.toString).take 200}"
    return { pre with bakeWhy := roots.map (·, why) }

def stages (imp : Import.Imported) (o : Options.Config) (roots : Array Name)
    (out : Array Mid.Out → CoreM Unit) (watch : Mid.Watch CoreM) (lib : Option LibTable := none) :
    CoreM (Except Mid.Err Mid.Ran × PassCache.Facts × Pre) := do
  let p0 := imp.program
  let (facts, pre) ← passInputs imp p0 {} fun pre => do
    let some lib := lib | return pre
    if o.flags.off .consteval then return pre
    bakeInputs lib imp.inp p0 pre
  let lib := lib.getD .empty
  let front ← gatherFront lib (← getEnv).mainModule imp p0 none facts pre o "" {} false
  let front := { front with leanRoots := front.leanRoots ++ roots }
  let r ← Mid.runPasses lib out front.index o watch
  return (r, facts, pre)

end Hpl.Driver
