namespace Hpl

abbrev Var := Nat

structure Decl where
  binders : List (Var × Nat)

def Decl.wants (d : Decl) : List (Var × Nat) := d.binders.filter (·.2 > 0)

def plantedKeyed (d : Decl) (x : Var) : Option Nat := d.wants.lookup x

def plantedLoop (d : Decl) (xs : List Var) : List Nat := xs.filterMap fun x => d.wants.lookup x

def plantedOnce (d : Decl) (xs : List Var) : List Nat :=
  let ws := d.wants
  xs.filterMap fun x => ws.lookup x

def plantedEach (ds : List Decl) : List Nat := ds.map fun d => d.wants.length

end Hpl
