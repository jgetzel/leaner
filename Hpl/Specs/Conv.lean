module

public import Hpl.Specs.Heap
public import Hpl.Specs.Cert.FloatBits
public import Hpl.Sem.Interp.Conv

import Hpl.Specs.WP

@[expose] public section

namespace Hpl.Interp.Conv

def wr (b : ByteArray) (off n : Nat) (v : UInt64) : ByteArray :=
  (List.range n).foldl (fun b i => b.set! (off + i) ((v >>> (8 * i).toUInt64).toUInt8)) b

end Hpl.Interp.Conv
