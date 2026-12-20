import Leaner.Annot
import Leaner.Annot.CLayout
import Leaner.Annot.Expect
@[noinline, c_callback cb, expect fail "port `s : shared String`: a cell holds one C scalar"]
def f (s : shared String) : UInt32 := s.length.toUInt32
