inductive Collation where
  | binary | nocase | rtrim
  deriving DecidableEq, Repr, Inhabited

inductive Aff where
  | none | text | numeric | integer | real | blob
  deriving DecidableEq, Repr, Inhabited

structure KeyInfo where
  colls : Array Collation := #[]
  desc : Array Bool := #[]
  limit : Nat := 1000000
  deriving Inhabited

abbrev Pgno := UInt32

inductive Access (E : Type) where
  | full
  | rowidEq (e : E)
  | rowidIn (items : Array E)
  | rowidRange (lo hi : Option (E × Bool))
  | index (root : Pgno) (ki : KeyInfo) (eqs : Array (E × Aff)) (lo hi : Option (E × Bool × Aff))
  | auto (keys : Array (Nat × E × Aff × Collation))
  | ordered (desc : Bool) (a : Access E)

def Access.map (f : α → β) : Access α → Access β
  | .ordered d a => .ordered d (a.map f)
  | .full => .full
  | .rowidEq e => .rowidEq (f e)
  | .rowidIn items => .rowidIn (items.map f)
  | .rowidRange lo hi => .rowidRange (lo.map fun (e, i) => (f e, i)) (hi.map fun (e, i) => (f e, i))
  | .index root ki eqs lo hi =>
    .index root ki (eqs.map fun (e, a) => (f e, a)) (lo.map fun (e, i, a) => (f e, i, a)) (hi.map fun (e, i, a) => (f e, i, a))
  | .auto keys => .auto (keys.map fun (s, e, a, c) => (s, f e, a, c))
