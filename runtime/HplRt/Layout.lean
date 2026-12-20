module

@[expose] public section

namespace HplRt.Layout

@[inline] def wordMax : USize := 0 - 1
@[inline] def w : USize := if wordMax == 0xFFFFFFFF then 4 else 8

namespace Hdr
@[inline] def csSz : USize := 4
@[inline] def other : USize := 6
@[inline] def tag : USize := 7
@[inline] def size : USize := 8
@[inline] def linMark : UInt8 := 0x80
end Hdr

namespace Tag
@[inline] def maxCtor : UInt8 := 243
@[inline] def promise : UInt8 := 244
@[inline] def closure : UInt8 := 245
@[inline] def array : UInt8 := 246
@[inline] def sarray : UInt8 := 248
@[inline] def string : UInt8 := 249
@[inline] def mpz : UInt8 := 250
@[inline] def thunk : UInt8 := 251
@[inline] def task : UInt8 := 252
@[inline] def ref : UInt8 := 253
@[inline] def external : UInt8 := 254
end Tag

namespace Ctor
@[inline] def fields : USize := 8
end Ctor

namespace Buf
@[inline] def size : USize := 8
@[inline] def cap : USize := 8 + w
@[inline] def data : USize := 8 + 2 * w
end Buf

namespace Str
@[inline] def len : USize := 8 + 2 * w
@[inline] def chars : USize := 8 + 3 * w
end Str

namespace Clo
@[inline] def fn : USize := 8
@[inline] def arity : USize := 8 + w
@[inline] def fixed : USize := 8 + w + 2
@[inline] def objs : USize := 8 + 2 * w
end Clo

namespace Cell
@[inline] def value : USize := 8
@[inline] def closure : USize := 8 + w
end Cell

namespace Ext
@[inline] def cls : USize := 8
@[inline] def data : USize := 8 + w
end Ext

namespace Prom
@[inline] def result : USize := 8
end Prom

namespace Mpz
@[inline] def alloc : USize := 8
@[inline] def size : USize := 12
@[inline] def d : USize := 16
@[inline] def limbs : USize := 24
end Mpz

namespace Tk
@[inline] def value : USize := 8
@[inline] def imp : USize := 16
@[inline] def job : USize := 24
@[inline] def fn : USize := 56
@[inline] def src : USize := 64
@[inline] def kind : USize := 72
@[inline] def flags : USize := 80
@[inline] def deps : USize := 88
@[inline] def nextDep : USize := 96
@[inline] def cellBytes : USize := 104
@[inline] def pureBytes : USize := 24
end Tk

namespace Hnd
@[inline] def fd : USize := 0
@[inline] def rpos : USize := 1
@[inline] def rlen : USize := 2
@[inline] def wlen : USize := 3
@[inline] def flags : USize := 4
@[inline] def cap : USize := 5
@[inline] def buf : USize := 6
@[inline] def prev : USize := 7
@[inline] def next : USize := 8
@[inline] def lock : USize := 9
@[inline] def words : USize := 10

namespace Flag
@[inline] def eof : UInt64 := 1
@[inline] def read : UInt64 := 4
@[inline] def write : UInt64 := 8
@[inline] def tty : UInt64 := 16
end Flag
end Hnd

def LayoutSpec : Prop := w = 4 ∨ w = 8

end HplRt.Layout
