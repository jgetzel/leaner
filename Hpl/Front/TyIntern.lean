module

public import Hpl.Front.IR.Ty

public section

namespace Hpl

structure TyIds where
  byFp : Std.HashMap UInt64 (List (Ty × Nat)) := {}
  next : Nat := 0
  kByFp : Std.HashMap UInt64 (List (Ty.Key × Nat)) := {}
  kNext : Nat := 0

def TyIds.internKey (s : TyIds) (k : Ty.Key) : Nat × TyIds :=
  let f := k.hash
  let cands := s.kByFp.getD f []
  match cands.find? (·.1 == k) with
  | some (_, i) => (i, s)
  | none => (s.kNext, { s with kByFp := s.kByFp.insert f ((k, s.kNext) :: cands), kNext := s.kNext + 1 })

def TyIds.intern (s : TyIds) (t : Ty) : Nat × TyIds :=
  let f := t.hash
  let cands := s.byFp.getD f []
  match cands.find? (·.1 == t) with
  | some (_, i) => (i, s)
  | none => (s.next, { s with byFp := s.byFp.insert f ((t, s.next) :: cands), next := s.next + 1 })

end Hpl
