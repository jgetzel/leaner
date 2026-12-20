import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[unboxed] structure Ent where
  x : Float32
  k : UInt32
  deriving Inhabited
@[extern "c_g"] opaque g (es : Array Ent) : Array Ent
@[expect decl, refuse "unboxed.convert" "f._hpl_slow:x_11" at "8" says "*`Ent` is @[unboxed]: box Array (Ent) for an argument of `g`*", refuse "unboxed.convert" "f._hpl_slow:x_12" at "8" says "*`Ent` is @[unboxed]: unbox Array (Ent) (x_8, the result of `g`)*", refuse "unboxed.convert" "f._hpl_fast:x_17" at "8" says "*`Ent` is @[unboxed]: box Array (Ent) for an argument of `g`*", refuse "unboxed.convert" "f._hpl_fast:x_18" at "8" says "*`Ent` is @[unboxed]: unbox Array (Ent) (x_8, the result of `g`)*"]
def f (es : Array Ent) (n : Nat) : Nat := match n with
  | 0 => es.size
  | n + 1 => f (g es) n
