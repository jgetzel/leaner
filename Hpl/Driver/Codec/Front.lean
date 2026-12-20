module

public import Hpl.Driver.Mid
public import Gear.Codec
import Gear.Codec.Derive
import Hpl.Front.Codec
import Hpl.Pass.Codec

public section

namespace Hpl.Codec
open Gear Gear.Codec
open Hpl

derive_codec Abi.ShapeData

derive_codec Mid.CallFns Mid.EdgeInfo Mid.NameInfo Expect.Line Import.KeepReason Mid.Front

derive_codec Options.FrontOptions Options.Runtime Options.Alloc Options.LinkOpts Options.OutOpts Options.TestOpts Options.Config Mid.Retry
  Mid.Staged

def _root_.Hpl.Mid.Staged.key (st : Mid.Staged) : ByteArray :=
  let o := st.opts
  let normalized := { st with
    cache := none
    front := { st.front with info := if o.out.explain then st.front.info else #[], monos := #[], joins := #[], fnCache := none }
    opts := { o with
      out := { o.out with timings := false, passCache := none }
      test := { o.test with passCacheCheck := false } } }
  Codec.encode ("Mid.Staged.5", normalized, st.front.info.map Prod.fst, st.front.linkRoots o.link.roots)

end Hpl.Codec
