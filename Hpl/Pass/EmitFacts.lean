module

public import Hpl.Pass.PassM
import Hpl.Pass.HeapFacts
import Hpl.Pass.ReuseFacts
import Hpl.Pass.LbFrame
import Hpl.Pass.Cold
import Hpl.Pass.DeclFacts
public import Hpl.Front.AbiLayout
import Hpl.Base.Target

public section

namespace Hpl.EmitFacts

def program (lay : Gear.Layout.Data) (p : Program) (exported : Decl → Bool := fun _ => false) (parallel : Bool := true) : Program :=
  DeclFacts.program lay (Cold.mark (p.mapDecls fun d => LbFrame.mark (ReuseFacts.mark (HeapFacts.mark p.extMap d)))) exported parallel

end Hpl.EmitFacts

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure EmitFactsP where
  parallel : Bool
  target : Gear.Layout.Data

def emitFacts : Pass Outside Unit phC phC where
  name := "emitfacts"
  Params := EmitFactsP
  params c _ := { parallel := !c.flags.off .par, target := c.flags.targetOrHost.layout }
  run prm o p :=
    let workers := Abi.workerOrigins p.decls
    let exported (d : Decl) := (Abi.record? workers o.hpli.contains o.copies d).isSome
    return (.out (EmitFacts.program prm.target p exported prm.parallel), ())

end Hpl.Pipeline.Passes
