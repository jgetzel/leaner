import Leaner.Annot.Expect
structure Inner where
  xs : Array Nat
  tag : Nat

structure Outer where
  name : String
  inner : Inner

def Outer.fill (o : Outer) : Nat → Outer
  | 0 => o
  | n + 1 => Outer.fill { o with inner := { o.inner with xs := o.inner.xs.push n } } n

def setN (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | n + 1 => setN (a.set! (n % a.size) n) n

def Outer.sum (o : Outer) : Nat → Nat
  | 0 => 0
  | n + 1 => o.inner.xs.size + o.inner.tag + o.name.length + Outer.sum o n

def Outer.keep (o : Outer) : Nat → List (Array Nat)
  | 0 => []
  | n + 1 => o.inner.xs :: Outer.keep o n

@[expect run, flags "-Z" "no-unbox",
  herr "^mode\\tOuter\\.fill[^\\t]*\\tx_[0-9]+\\texclusive\\t([^\\t]*,)?1\\.0(,|$)" under "--explain",
  herr "^mode\\tsetN[^\\t]*\\tx_[0-9]+\\texclusive\\t([^\\t]*,)?ε(,|$)" under "--explain",
  herr "^mode\\tOuter\\.sum[^\\t]*\\tx_[0-9]+\\tborrowed\\t" under "--explain",
  herr "^mode\\tOuter\\.keep[^\\t]*\\tx_[0-9]+\\t(owned|borrowed)\\t" under "--explain",
  herr "^mode\\tOuter\\.(sum|keep)[^\\t]*\\t[^\\t]*\\texclusive" under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let k := 5 + args.length
  let o : Outer := { name := "outer", inner := { xs := #[1, 2], tag := 7 } }
  let o2 := o.fill k
  IO.println s!"{o.inner.xs} {o2.inner.xs} {o2.name} {o2.inner.tag}"
  let a := Array.replicate (k + 2) 0
  IO.println s!"{a} {setN a k}"
  IO.println s!"{o2.sum k} {(o2.keep 3).map (·.size)}"
