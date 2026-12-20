import Std.Data.HashMap

structure P where
  a : UInt64
  b : UInt64

namespace SpecLib

def sumP (xs : Array P) : UInt64 := xs.foldl (fun s p => s + p.a * p.b) 0

def fill (n : Nat) : Std.HashMap UInt64 UInt64 := Id.run do
  let mut m : Std.HashMap UInt64 UInt64 := {}
  for i in [0:n] do
    m := m.insert i.toUInt64 (i.toUInt64 * 3)
  return m

def look (m : Std.HashMap UInt64 UInt64) (k : UInt64) : UInt64 := m.getD k 0

@[nospecialize] def lookWith (f : UInt64 → UInt64) (m : Std.HashMap UInt64 UInt64) (k : UInt64) : UInt64 := f (m.getD k 0)

end SpecLib
