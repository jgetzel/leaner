module

import Hpl.Front.CodeKit
import Hpl.Front.IRUtil
import Hpl.Pass.Unbox.Code
import Hpl.Pass.Unbox.Facts
public import Hpl.Pass.PassTypes
import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Realize

public section

namespace Hpl.Unbox

open Std

def hplSig (e : ExtFn) : ExtFn :=
  match e.kind with
  | .hpl _ ps r => { e with params := (e.params.zip ps).map (fun (p, ty) => { p with ty }), ret := r }
  | _ => e

def finish (q : Program) : Except Error Program := do
  let decls ← q.decls.mapM (cellReads none)
  pure ((q.withDecls decls).withExts (q.exts.map hplSig))

end Hpl.Unbox
