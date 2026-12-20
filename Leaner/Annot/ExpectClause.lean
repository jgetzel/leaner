module

public section

inductive AllocMetric where
  | total
  | peak (first : Nat)
  | frames
  deriving Inhabited, Repr, BEq

structure AllocTerm where
  neg : Bool
  lean : Bool
  metric : AllocMetric
  args : String
  deriving Inhabited, Repr, BEq

structure MOpts where
  «from» : Option String := none
  «until» : List String := []
  except : Option String := none
  lib : Option String := none
  fails : Bool := false
  bind : Option (Bool × String × String) := none
  «of» : Option String := none
  sum : Bool := false
  json : Bool := false
  deriving Inhabited, Repr, BEq

inductive Cnt where
  | exact (n : Nat)
  | atLeast (n : Nat)
  | atMost (n : Nat)
  deriving Inhabited, Repr, BEq

structure Exec where
  args : List String := []
  stdin : Option String := none
  env : List String := []
  exit : Nat := 0
  out : List String := []
  err : List String := []
  errOnly : List String := []
  stack : Option Nat := none
  deriving Inhabited, Repr, BEq

inductive ExpectClause where
  | budget (key : String) (n : Nat)
  | decl
  | emitted
  | run
  | flags (args : List String)
  | explain (bound : Bool) (fields : List String) (count : Option Nat)
  | refuse (id node : String) (pos other msg : Option String)
  | cmatch (neg : Bool) (src : String) (last : Bool) (res : List String) (fn under : Option String) (cnt : Option Cnt) (o : MOpts)
  | oracle (res : List String) (of : Option String) (under : Option String) (cnt : Option Cnt)
  | sh (cmd : String)
  | ignore (res : List String)
  | variant (flags : String) (ign : Option String) (exit : Option Nat)
  | cmd (argv : List String) (exit : Nat)
  | agree (args : List String) (under stages : Option String)
  | fail (res : List String)
  | exec (x : Exec)
  | objm (neg : Bool) (re tool : String) (under : Option String)
  | cflags (flags : List String) (err : List String)
  | child (run : Bool) (args : List String)
  | libflags (args : List String)
  | hpli
  | src (path : String)
  | mutant (re : String) (scope : Option String) (repl : String) (under : Option String)
  | samec (re repl under : String)
  | smaller (num den : Nat) (than : Option String)
  | without (res : List String) (under : Option String)
  | memcap (gib : Nat)
  | within (secs : Nat)
  | exceeds (re : String) (under : Option String) (than : String)
  | counts (a : String) (au : Option String) (eq : Bool) (b : String) (bu : Option String)
  | twin (res : List String) (under : Option String)
  | leanlib (libs : List String)
  | allocs (terms : List AllocTerm) (rel : String) (n : Nat)
  | schema
  | sites (keys : List String)
  deriving Inhabited, Repr, BEq

def ExpectClause.budgets (cs : List ExpectClause) : List (String × Nat) :=
  cs.filterMap fun | .budget k n => some (k, n) | _ => none

def expectKeys : List String := ["alloc", "box", "uniq", "cat", "conv", "bignum", "lean_call", "miss"]

end
