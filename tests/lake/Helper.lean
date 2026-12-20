@[noinline] def step (x y : UInt64) : UInt64 := if x < y then x * 31 + y else (x ^^^ y) - 7

structure Tab where
  keys : Array UInt64
  vals : Array UInt64

namespace Tab
def find (t : Tab) (k : UInt64) : Nat := Id.run do
  for i in [0:t.keys.size] do
    if t.keys[i]! == k then return i
  return t.keys.size

def add (t : Tab) (k v : UInt64) : Tab :=
  let i := t.find k
  if i < t.keys.size then
    let old := t.vals[i]!
    { t with vals := t.vals.set! i (if old > v then old - v else old + v * 3) }
  else if t.keys.size >= 64 then
    let j := (k % 64).toNat
    { t with keys := t.keys.set! j k, vals := t.vals.set! j (v ^^^ t.vals[j]!) }
  else { t with keys := t.keys.push k, vals := t.vals.push v }

def total (t : Tab) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:t.keys.size] do
    s := s * (31 : UInt64) + t.keys[i]! + (t.vals[i]! >>> 3)
  return s
end Tab
