import Leaner.Annot
import Leaner.Annot.Expect

@[noinline] def makeState (capacity : Nat) (tag : UInt64) : unique (Array Nat) × UInt64 :=
  (Array.mkEmpty capacity, tag)

@[expect src "tests/corpus/lean/Parser.lean",
  c "= hpl_u_lean_byte_array_push\\(" in "\\.gen\\.spec_2\\._redArg\\._hpl_t\\._hpl_fast$" under "-Z disable=callpat" × 2,
  c "= hpl_u_lean_byte_array_push\\(" in "\\.gen\\.spec_2\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$" × 2,
  c "= hpl_u_lean_byte_array_push\\(" in "\\.gen\\.spec_2\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_slow$" × 1,
  c "= hpl_u_lean_byte_array_push\\(" in "\\.gen\\.spec_2\\._redArg\\._hpl_t\\._hpl_fast$" under "-Z disable=callpat,proj-uniq" × 2,
  c "= hpl_u_lean_byte_array_push\\(" in "\\.gen\\.spec_2\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_fast$" under "-Z disable=proj-uniq" × 2,
  c "= hpl_u_lean_byte_array_push\\(" in "\\.gen\\.spec_2\\._redArg\\._hpl_t\\._hpl_cp_[0-9]+\\._hpl_slow$" under "-Z disable=proj-uniq" × 1,
  c "^(x_[0-9]+) = lean_ctor_get\\(x_[0-9]+, 0\\);$" "…"
    "return hpl_l_List_toArrayAux___redArg___hpl__lib___hpl__f[0-9a-f]+[^ (]*___hpl_u\\(x_[0-9]+, \\1\\);$"
    in "^appendFromState$" of "tests/compile/RcParser.lean" under "--runtime lean -Z no-unbox",
  c "^(x_[0-9]+) = lean_ctor_get\\(x_[0-9]+, 0\\);$" "…"
    "return hpl_l_List_toArrayAux___redArg___hpl__lib___hpl_in_[^ (]+\\(x_[0-9]+, \\1\\);$"
    in "^appendFromState$" of "tests/compile/RcParser.lean" under "--runtime lean -Z no-unbox -Z disable=proj-uniq",
  c "= hpl_u_lean_array_push\\(" in "^List\\.toArrayAux\\._redArg\\._hpl_lib\\._hpl_f[0-9a-f]+$"
    of "tests/compile/RcParser.lean" under "--runtime lean -Z no-unbox",
  c "= lean_array_push\\(" in "^List\\.toArrayAux\\._redArg\\._hpl_lib$"
    of "tests/compile/RcParser.lean" under "--runtime lean -Z no-unbox -Z disable=proj-uniq"]
def appendFromState (capacity : Nat) (tag : UInt64) (items : List Nat) : Array Nat :=
  items.toArrayAux (makeState capacity tag).1

def appendKeepingBuffer (buffer : Array Nat) (items : List Nat) : Array Nat × Array Nat :=
  (buffer, items.toArrayAux buffer)
