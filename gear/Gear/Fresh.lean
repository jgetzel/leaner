module

public import Std.Data.HashSet.Basic
import Std.Data.HashSet.Lemmas

public section

namespace Gear.Fresh

open Lean

def cand (n : Name) : Nat → Name
  | 0 => n
  | k + 1 => .num n (k + 1)

def firstFree (used : Std.HashSet Name) (n : Name) (i : Nat) : (fuel : Nat) → Option Nat
  | 0 => none
  | f + 1 => if !used.contains (cand n i) then some i else firstFree used n (i + 1) f

def pick (used : Std.HashSet Name) (n : Name) : Name :=
  match firstFree used n 0 (used.size + 1) with
  | some k => cand n k
  | none => n

def take (used : Std.HashSet Name) (n : Name) : Name × Std.HashSet Name :=
  let r := pick used n
  (r, used.insert r)

end Gear.Fresh
