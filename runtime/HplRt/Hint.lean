module

public import Leaner.Annot.Hint

open Leaner

@[expose] public section

namespace HplRt

@[unlikely, noinline] def unlikely (b : Bool) : Bool := b

end HplRt
