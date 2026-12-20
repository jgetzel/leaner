module

@[expose] public section

namespace HplRt

inductive ErrKind where
  | ok | alreadyExists | other | resourceBusy | resourceVanished | unsupported | hardwareFault | unsatisfiedConstraints
  | illegalOperation | protocolError | timeExpired | interrupted | noFileOrDirectory | invalidArgument | permissionDenied
  | resourceExhausted | inappropriateType | noSuchThing | unexpectedEof
  deriving Repr, DecidableEq

namespace ErrKind

@[inline] def count : Nat := ErrKind.unexpectedEof.ctorIdx + 1
@[inline] def code (k : ErrKind) : UInt32 := k.ctorIdx.toUInt32
@[inline] def ofCode (c : UInt32) : ErrKind := if c.toNat < count then ErrKind.ofNat c.toNat else .other

end ErrKind

namespace Errno
@[inline] def noent : UInt32 := 2
@[inline] def badf : UInt32 := 9
@[inline] def nomem : UInt32 := 12
@[inline] def inval : UInt32 := 22
@[inline] def nametoolong : UInt32 := 36
@[inline] def nobufs : UInt32 := 105
end Errno

namespace FileMode
@[inline] def read : UInt32 := 1
@[inline] def write : UInt32 := 2
@[inline] def append : UInt32 := 4
@[inline] def create : UInt32 := 8
@[inline] def truncate : UInt32 := 16
@[inline] def exclusive : UInt32 := 32
@[inline] def priv : UInt32 := 64
end FileMode

def ErrKindSpec : Prop := ∀ c : UInt32, c.toNat < ErrKind.count → (ErrKind.ofCode c).code = c

#guard
  let segs := ((include_str "../platform/hpl_plat.h").splitOn "enum {").tail.map fun s => (s.splitOn "}").head!
  let tr (s : String) : String := s.trimAscii.toString
  let items (s : String) : List (String × Option Nat) := (s.splitOn ",").map fun e =>
    match (tr e).splitOn "=" with
    | [n, v] => (((tr n).drop 9).toString, (tr v).toNat?)
    | _ => (((tr e).drop 9).toString, none)
  let snake (k : ErrKind) : String :=
    let n := ((((repr k).pretty.splitOn ".").getLast!))
    (n.foldl (fun acc c => if c.isUpper then (acc.push '_').push c else acc.push c) "").toUpper
  let errs := (segs.head?.map items).getD []
  let files := ((segs.find? (·.contains "HPL_PLAT_FILE_READ")).map items).getD []
  errs.map (·.1) == (List.range ErrKind.count).map (fun i => snake (ErrKind.ofNat i)) &&
  files == [("FILE_READ", some FileMode.read.toNat), ("FILE_WRITE", some FileMode.write.toNat), ("FILE_APPEND", some FileMode.append.toNat),
            ("FILE_CREATE", some FileMode.create.toNat), ("FILE_TRUNCATE", some FileMode.truncate.toNat),
            ("FILE_EXCLUSIVE", some FileMode.exclusive.toNat), ("FILE_PRIVATE", some FileMode.priv.toNat)]

end HplRt
