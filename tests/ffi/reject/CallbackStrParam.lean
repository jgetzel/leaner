import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "parameter `s : String` has no C representation"]
def f (s : String) : UInt32 := s.length.toUInt32
