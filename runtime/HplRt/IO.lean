module

public import HplRt.Console
public import HplRt.Fmt
public import HplRt.ErrKind
public import Std.Time.DateTime.Timestamp

@[expose] public section

set_option compiler.extract_closed false

namespace HplRt.IO
open HplRt.Layout

def putStr (fd : UInt32) (s : @& String) : BaseIO Unit := do
  let _ ← Console.bytes fd (← Console.strData s) s.utf8ByteSize.toUSize
  let _ ← Console.keepStr s

@[noinline] def uncaught (e : IO.Error) : BaseIO Unit :=
  putStr 2 ("uncaught exception: " ++ toString e ++ "\n")

open IO.FS (Handle)

@[extern "hpl_rt_slot"] opaque slot (i : UInt32) : BaseIO UInt64
@[extern "hpl_mem_etext"] opaque etext : BaseIO USize
@[extern "hpl_mem_as_ba"] opaque asBa (a : USize) : BaseIO ByteArray
@[extern "hpl_mem_as_str"] opaque asStr (a : USize) : BaseIO String

def baNewAt (n : USize) : BaseIO USize := do
  let r ← Mem.ioObjAlloc (Buf.data + n)
  let _ ← Copy.header r Tag.sarray 1
  let _ ← Mem.store (r + Buf.size) n
  let _ ← Mem.store (r + Buf.cap) n
  return r

def baNew (n : USize) : BaseIO ByteArray := do asBa (← baNewAt n)

def baSetSize (b : ByteArray) (n : USize) : BaseIO ByteArray := do
  let _ ← Mem.store ((← Console.baData b) - Buf.data + Buf.size) n
  return b

def strFromBytes (b : @& ByteArray) (off n : USize) : BaseIO String := do
  let r ← Copy.mkStringFrom ((← Console.baData b) + off) n
  let _ ← Console.keepBa b
  asStr r

def errText : BaseIO String := do
  let p ← etext
  if p == 0 then return ""
  asStr (← Copy.mkString p)

def mkErr (e : UInt64) (fn : Option String) : BaseIO IO.Error := do
  let raw : UInt32 := (e >>> 32).toUInt32
  let t ← errText
  let details := if t.isEmpty then "Unknown system error -" ++ Fmt.decimal raw.toNat else t
  let f := fn.getD ""
  return match ErrKind.ofCode e.toUInt32 with
    | .alreadyExists => .alreadyExists fn raw details
    | .resourceBusy => .resourceBusy raw details
    | .resourceVanished => .resourceVanished raw details
    | .unsupported => .unsupportedOperation raw details
    | .hardwareFault => .hardwareFault raw details
    | .unsatisfiedConstraints => .unsatisfiedConstraints raw details
    | .illegalOperation => .illegalOperation raw details
    | .protocolError => .protocolError raw details
    | .timeExpired => .timeExpired raw details
    | .interrupted => .interrupted f raw details
    | .noFileOrDirectory => .noFileOrDirectory f raw details
    | .invalidArgument => .invalidArgument fn raw details
    | .permissionDenied => .permissionDenied fn raw details
    | .resourceExhausted => .resourceExhausted fn raw details
    | .inappropriateType => .inappropriateType fn raw details
    | .noSuchThing => .noSuchThing fn raw details
    | .unexpectedEof => .unexpectedEof
    | .ok | .other => .otherError raw details

def fail {α : Type} (e : UInt64) (fn : Option String := none) : IO α := do throw (← mkErr e fn)

def nulError {α : Type} (s : String) : IO α :=
  throw (.invalidArgument (some s) Errno.inval "string contains NUL bytes")

def hasNul (s : @& String) : BaseIO Bool := do
  let n := s.utf8ByteSize.toUSize
  let k ← Copy.strlenFrom (← Console.strData s) 0 n
  let _ ← Console.keepStr s
  return k < n

@[inline] def check (e : UInt64) (fn : Option String := none) : IO Unit := do
  if e != 0 then fail e fn

@[inline] def withPath {α : Type} (fn : System.FilePath) (k : String → IO α) : IO α := do
  let p := fn.toString
  if ← hasNul p then nulError p
  k p

@[inline] def pathOp (fn : System.FilePath) (op : String → BaseIO UInt64) : IO Unit :=
  withPath fn fun p => do check (← op p) (some p)

@[extern "hpl_rt_env_get"] opaque envGet (name : @& String) (b : ByteArray) : BaseIO ByteArray
@[extern "hpl_rt_realpath"] opaque pathReal (p : @& String) (b : ByteArray) : BaseIO ByteArray
@[extern "hpl_rt_current_dir"] opaque pathCwd (b : ByteArray) : BaseIO ByteArray
@[extern "hpl_rt_app_path"] opaque pathApp (b : ByteArray) : BaseIO ByteArray

partial def textLoop (kind : UInt8) (s : @& String) (cap : USize) : BaseIO (UInt64 × String) := do
  let b ← baNew cap
  let b ← match kind with
    | 0 => envGet s b
    | 1 => pathReal s b
    | 2 => pathCwd b
    | _ => pathApp b
  let e ← slot 0
  if e != 0 then return (e, "")
  let n := (← slot 1).toUSize
  if n + 1 > cap then textLoop kind s (n + 1) else return (0, ← strFromBytes b 0 n)

@[extern "hpl_rt_clock_mono"] opaque clockMono : BaseIO UInt64
@[extern "hpl_rt_clock_wall"] opaque clockWall : BaseIO UInt64
@[extern "hpl_rt_random"] opaque randomFill (b : ByteArray) : BaseIO ByteArray

def monoNanosNow : BaseIO Nat := do return (← clockMono).toNat
def monoMsNow : BaseIO Nat := do return (← clockMono).toNat / 1000000

def getCurrentTime : IO Std.Time.Timestamp := do
  check (← clockWall)
  let sec := (← slot 1).toInt64.toInt
  let ns := (← slot 2).toNat
  if h : ns < 1000000000 then
    if neg : sec < 0 ∧ ns > 0 then
      return .ofDurationSinceUnixEpoch ⟨⟨sec + 1⟩, ⟨(ns : Int) - 1000000000, by omega⟩, by simp; omega⟩
    else
      return .ofDurationSinceUnixEpoch ⟨⟨sec⟩, ⟨(ns : Int), by omega⟩, by simp; omega⟩
  throw (.invalidArgument none Errno.inval "wall clock nanoseconds out of range")

def timeit {α : Type} (msg : @& String) (fn : IO α) : IO α := do
  let t0 ← clockMono
  let r ← fn.toBaseIO
  let line := msg ++ " " ++ Fmt.timeText ((← clockMono) - t0)
  let _ ← Console.errLine2 (← Console.strData line) line.utf8ByteSize.toUSize 0 0
  let _ ← Console.keepStr line
  match r with
  | .ok a => pure a
  | .error e => throw e

def getRandomBytes (n : USize) : IO ByteArray := do
  if n == 0 then return ByteArray.empty
  if n.toNat > 2 ^ 48 then throw (.resourceExhausted none Errno.nomem "not enough memory")
  let b ← baNew n
  let b ← randomFill b
  let e ← slot 0
  check e
  return b

def getEnv (var : @& String) : BaseIO (Option String) := do
  if ← hasNul var then return none
  let (e, s) ← textLoop 0 var 256
  return if e == 0 then some s else none

@[extern "hpl_rt_stat"] opaque pathStat (p : @& String) (follow : Bool) : BaseIO UInt64
@[extern "hpl_rt_remove"] opaque pathRemove (p : @& String) : BaseIO UInt64
@[extern "hpl_rt_rename"] opaque pathRename (a b : @& String) : BaseIO UInt64
@[extern "hpl_rt_dir_create"] opaque dirCreate (p : @& String) : BaseIO UInt64
@[extern "hpl_rt_dir_remove"] opaque dirRemove (p : @& String) : BaseIO UInt64
@[extern "hpl_rt_dir_open"] opaque dirOpen (p : @& String) : BaseIO UInt64
@[extern "hpl_rt_dir_next"] opaque dirNext (d : UInt64) (b : ByteArray) : BaseIO ByteArray
@[extern "hpl_rt_dir_close"] opaque dirClose (d : UInt64) : BaseIO Unit

def metaOf (follow : Bool) (fn : System.FilePath) : IO IO.FS.Metadata := withPath fn fun p => do
  check (← pathStat p follow) (some p)
  let size ← slot 1
  let links ← slot 2
  let aSec ← slot 3
  let mSec ← slot 4
  let aNs ← slot 5
  let mNs ← slot 6
  let ty ← slot 7
  return { accessed := { sec := aSec.toInt64.toInt, nsec := aNs.toUInt32 }, modified := { sec := mSec.toInt64.toInt, nsec := mNs.toUInt32 }
           byteSize := size, numLinks := links
           type := if ty == 0 then .dir else if ty == 1 then .file else if ty == 2 then .symlink else .other }

def metadata (fn : @& System.FilePath) : IO IO.FS.Metadata := metaOf true fn
def symlinkMetadata (fn : @& System.FilePath) : IO IO.FS.Metadata := metaOf false fn

def removeFile (fn : @& System.FilePath) : IO Unit := pathOp fn (fun p => pathRemove p)

def removeDir (fn : @& System.FilePath) : IO Unit := pathOp fn (fun p => dirRemove p)

def createDir (fn : @& System.FilePath) : IO Unit := pathOp fn (fun p => dirCreate p)

def rename (a b : @& System.FilePath) : IO Unit := withPath a fun a => withPath b fun b => do
  check (← pathRename a b) (some (a ++ " and/or " ++ b))

def realPath (fn : System.FilePath) : IO System.FilePath := withPath fn fun p => do
  let (e, s) ← textLoop 1 p 512
  if e != 0 then throw (.noFileOrDirectory p Errno.noent "")
  return s

def appPath : IO System.FilePath := do
  let (e, s) ← textLoop 3 "" 512
  if e != 0 then throw (.userError "failed to locate application")
  return s

def currentDir : IO System.FilePath := do
  let (e, s) ← textLoop 2 "" 512
  if e != 0 then throw (.userError "failed to retrieve current working directory")
  return s

partial def readDirLoop (d : UInt64) (root : System.FilePath) (acc : Array IO.FS.DirEntry) : IO (Array IO.FS.DirEntry) := do
  let b ← baNew 4096
  let b ← dirNext d b
  let e ← slot 0
  if e != 0 then dirClose d; fail e (some root.toString)
  let n := (← slot 1).toUSize
  if n == 0 then dirClose d; return acc
  if n ≥ 4096 then dirClose d; throw (.resourceExhausted (some root.toString) Errno.nametoolong "name too long")
  readDirLoop d root (acc.push { root := root, fileName := ← strFromBytes b 0 n })

def readDir (fn : @& System.FilePath) : IO (Array IO.FS.DirEntry) := withPath fn fun p => do
  check (← dirOpen p) (some p)
  readDirLoop (← slot 1) fn #[]

@[extern "hpl_mem_h_reg"] opaque hReg : BaseIO USize
@[extern "hpl_mem_h_external"] opaque hExternal (d : USize) : BaseIO (Option Handle)
@[extern "hpl_mem_h_data"] opaque hData (h : @& Handle) : BaseIO USize
@[extern "hpl_mem_keep"] opaque keepH (h : @& Handle) : BaseIO UInt8
@[extern "hpl_mem_file_read"] opaque fileRead (f : UInt64) (p n : USize) : BaseIO UInt64
@[extern "hpl_mem_file_write"] opaque fileWrite (f : UInt64) (p n : USize) : BaseIO UInt64
@[extern "hpl_mem_file_write_quiet"] opaque fileWriteQuiet (f : UInt64) (p n : USize) : BaseIO UInt8
@[extern "hpl_mem_file_close"] opaque fileClose (f : UInt64) : BaseIO UInt8
@[extern "hpl_mem_file_seek"] opaque fileSeek (f : UInt64) (off : Int64) (whence : UInt32) : BaseIO UInt64
@[extern "hpl_mem_file_truncate"] opaque fileTruncate (f : UInt64) (size : UInt64) : BaseIO UInt64
@[extern "hpl_mem_file_is_tty"] opaque fileIsTty (f : UInt64) : BaseIO Bool
@[extern "hpl_mem_file_lock"] opaque fileLock (f : UInt64) (exclusive wait : Bool) : BaseIO UInt64
@[extern "hpl_mem_file_unlock"] opaque fileUnlock (f : UInt64) : BaseIO UInt64
@[extern "hpl_rt_open"] opaque fileOpen (p : @& String) (mode : UInt32) : BaseIO UInt64

@[inline] def wordAt (i : USize) : USize := Buf.data + i * w
@[inline] def ld (d i : USize) : BaseIO USize := Mem.load (d + wordAt i)
@[inline] def st (d i v : USize) : BaseIO UInt8 := Mem.store (d + wordAt i) v
@[inline] def bufAt (d : USize) : BaseIO USize := do return (← ld d Hnd.buf) + Buf.data
@[inline] def fdOf (d : USize) : BaseIO UInt64 := do return (← ld d Hnd.fd).toUInt64

@[inline] def withHandle {α : Type} (h : @& Handle) (f : USize → BaseIO α) : BaseIO α := do
  let r ← f (← hData h)
  let _ ← keepH h
  return r

def hGet (h : @& Handle) (i : USize) : BaseIO UInt64 := withHandle h fun d => do return (← ld d i).toUInt64

def hSet (h : @& Handle) (i : USize) (v : UInt64) : BaseIO Unit := withHandle h fun d => do
  let _ ← st d i v.toUSize
  pure ()

def hByte (h : @& Handle) (i : USize) : BaseIO UInt8 := withHandle h fun d => do Mem.ioLoad8 (← bufAt d) i

def hFill (h : @& Handle) : BaseIO UInt64 := withHandle h fun d => do
  if (← ld d Hnd.flags) &&& Hnd.Flag.tty.toUSize != 0 then let _ ← Console.outFlushLine
  let e ← fileRead (← fdOf d) (← bufAt d) (← ld d Hnd.cap)
  let _ ← st d Hnd.rpos 0
  let _ ← st d Hnd.rlen (← slot 1).toUSize
  return e

def hDrain (h : @& Handle) : BaseIO UInt64 := withHandle h fun d => do
  let n ← ld d Hnd.wlen
  let _ ← st d Hnd.wlen 0
  if n != 0 then fileWrite (← fdOf d) (← bufAt d) n else pure 0

def hReadInto (h : @& Handle) (b : ByteArray) (off n : USize) : BaseIO ByteArray := withHandle h fun d => do
  let _ ← fileRead (← fdOf d) ((← Console.baData b) + off) n
  return b

def hWriteBa (h : @& Handle) (b : @& ByteArray) (off n : USize) : BaseIO UInt64 := withHandle h fun d => do
  let e ← fileWrite (← fdOf d) ((← Console.baData b) + off) n
  let _ ← Console.keepBa b
  return e

def hWriteStr (h : @& Handle) (s : @& String) (off n : USize) : BaseIO UInt64 := withHandle h fun d => do
  let e ← fileWrite (← fdOf d) ((← Console.strData s) + off) n
  let _ ← Console.keepStr s
  return e

@[inline] def putAt (d p n : USize) : BaseIO UInt8 := do
  let w ← ld d Hnd.wlen
  let _ ← Mem.ioCopy ((← bufAt d) + w) p n
  st d Hnd.wlen (w + n)

def hPutBa (h : @& Handle) (b : @& ByteArray) (off n : USize) : BaseIO Unit := withHandle h fun d => do
  let _ ← putAt d ((← Console.baData b) + off) n
  let _ ← Console.keepBa b
  pure ()

def hPutStr (h : @& Handle) (s : @& String) (off n : USize) : BaseIO Unit := withHandle h fun d => do
  let _ ← putAt d ((← Console.strData s) + off) n
  let _ ← Console.keepStr s
  pure ()

def baByte (b : @& ByteArray) (i : USize) : BaseIO UInt8 := do
  let v ← Mem.ioLoad8 (← Console.baData b) i
  let _ ← Console.keepBa b
  return v

def strByte (s : @& String) (i : USize) : BaseIO UInt8 := do
  let v ← Mem.ioLoad8 (← Console.strData s) i
  let _ ← Console.keepStr s
  return v

def hOutStr (h : @& Handle) (off n : USize) : BaseIO String := do
  asStr (← withHandle h fun d => do Copy.mkStringFrom ((← bufAt d) + off) n)

def hOutBa (h : @& Handle) (off n : USize) : BaseIO ByteArray := do
  asBa (← withHandle h fun d => do
    let r ← baNewAt n
    let _ ← Mem.ioCopy (r + Buf.data) ((← bufAt d) + off) n
    pure r)

def hOutTo (h : @& Handle) (off : USize) (b : ByteArray) (dst n : USize) : BaseIO ByteArray := withHandle h fun d => do
  let _ ← Mem.ioCopy ((← Console.baData b) + dst) ((← bufAt d) + off) n
  return b

def hSeek (h : @& Handle) (off : Int64) (whence : UInt32) : BaseIO UInt64 := withHandle h fun d => do
  fileSeek (← fdOf d) off whence

def hTruncate (h : @& Handle) (size : UInt64) : BaseIO UInt64 := withHandle h fun d => do
  fileTruncate (← fdOf d) size

def hIsTty (h : @& Handle) : BaseIO Bool := withHandle h fun d => do fileIsTty (← fdOf d)

def hLock (h : @& Handle) (exclusive wait : Bool) : BaseIO UInt64 := withHandle h fun d => do
  fileLock (← fdOf d) exclusive wait

def hUnlock (h : @& Handle) : BaseIO UInt64 := withHandle h fun d => do fileUnlock (← fdOf d)

def hAcquire (h : @& Handle) : BaseIO UInt8 := withHandle h fun d => do Once.lock (d + wordAt Hnd.lock)

def hRelease (h : @& Handle) : BaseIO UInt8 := withHandle h fun d => do Once.store32 (d + wordAt Hnd.lock) 0

@[inline] def locked (h : @& Handle) (f : IO α) : IO α := do
  let _ ← hAcquire h
  try f finally let _ ← hRelease h

def link (d : USize) : BaseIO UInt8 := do
  let r ← hReg
  let _ ← Once.lock (r + w)
  let first ← Mem.load r
  let _ ← st d Hnd.prev 0
  let _ ← st d Hnd.next first
  if first != 0 then let _ ← st first Hnd.prev d
  let _ ← Mem.store r d
  Once.store32 (r + w) 0

def unlink (d : USize) : BaseIO UInt8 := do
  let r ← hReg
  let _ ← Once.lock (r + w)
  let p ← ld d Hnd.prev
  let n ← ld d Hnd.next
  let _ ← if p != 0 then st p Hnd.next n else Mem.store r n
  if n != 0 then let _ ← st n Hnd.prev p
  Once.store32 (r + w) 0

def drainQuiet (d : USize) : BaseIO UInt8 := do
  let n ← ld d Hnd.wlen
  if n == 0 then return 0
  let _ ← st d Hnd.wlen 0
  fileWriteQuiet (← fdOf d) (← bufAt d) n

partial def drainFrom (d : USize) : BaseIO UInt8 := do
  if d == 0 then return 0
  let _ ← drainQuiet d
  drainFrom (← ld d Hnd.next)

def hNew (file : UInt64) (flags : UInt64) (cap : USize) : BaseIO (Option Handle) := do
  let flags := if ← fileIsTty file then flags ||| Hnd.Flag.tty else flags
  let d ← baNewAt (Hnd.words * w)
  let buf ← baNewAt cap
  let _ ← st d Hnd.fd file.toUSize
  let _ ← st d Hnd.rpos 0
  let _ ← st d Hnd.rlen 0
  let _ ← st d Hnd.wlen 0
  let _ ← st d Hnd.flags flags.toUSize
  let _ ← st d Hnd.cap cap
  let _ ← st d Hnd.buf buf
  let _ ← st d Hnd.lock 0
  let _ ← link d
  hExternal d

def finalizeIO (d : USize) : BaseIO UInt8 := do
  let _ ← drainQuiet d
  let _ ← fileClose (← fdOf d)
  let _ ← unlink d
  let _ ← Mem.ioDecRef (← ld d Hnd.buf)
  Mem.ioDecRef d

def flushAllIO : BaseIO UInt8 := do
  let r ← hReg
  let _ ← Once.lock (r + w)
  let _ ← drainFrom (← Mem.load r)
  Once.store32 (r + w) 0

def mk (fn : @& System.FilePath) (mode : IO.FS.Mode) : IO Handle := withPath fn fun p => do
  let (m, fl) : UInt32 × UInt64 := match mode with
    | .read => (FileMode.read, Hnd.Flag.read)
    | .write => (FileMode.write ||| FileMode.create ||| FileMode.truncate, Hnd.Flag.write)
    | .writeNew => (FileMode.write ||| FileMode.create ||| FileMode.truncate ||| FileMode.exclusive, Hnd.Flag.write)
    | .readWrite => (FileMode.read ||| FileMode.write, Hnd.Flag.read ||| Hnd.Flag.write)
    | .append => (FileMode.write ||| FileMode.create ||| FileMode.append, Hnd.Flag.write)
  check (← fileOpen p m) (some p)
  match ← hNew (← slot 1) fl 4096 with
  | some h => return h
  | none => throw (.userError "IO.FS.Handle.mk: no handle")

@[extern "hpl_rt_link"] opaque pathLink (a b : @& String) : BaseIO UInt64
@[extern "hpl_rt_chmod"] opaque pathChmod (p : @& String) (mode : UInt32) : BaseIO UInt64
@[extern "hpl_rt_dir_create_private"] opaque dirCreatePrivate (p : @& String) : BaseIO UInt64

def hardLink (orig link : @& System.FilePath) : IO Unit := withPath orig fun a => withPath link fun b => do
  check (← pathLink a b) (some a)

def setAccessRights (fn : @& System.FilePath) (mode : UInt32) : IO Unit := pathOp fn (pathChmod · mode)

def lastByte (s : @& String) : BaseIO UInt8 := do
  let n := s.utf8ByteSize.toUSize
  if n == 0 then return 0
  let b ← Mem.ioLoad8 (← Console.strData s) (n - 1)
  let _ ← Console.keepStr s
  return b

def tmpEnv : BaseIO String := do
  if let some d ← getEnv "TMPDIR" then return d
  if let some d ← getEnv "TMP" then return d
  if let some d ← getEnv "TEMP" then return d
  if let some d ← getEnv "TEMPDIR" then return d
  return "/tmp"

def tmpBase : IO String := do
  let d ← tmpEnv
  let n := d.utf8ByteSize.toUSize
  if n ≥ 4096 then throw (.resourceExhausted none Errno.nobufs "no buffer space available")
  if n == 0 then throw (.noFileOrDirectory "" Errno.noent "no such file or directory")
  let s ← if n > 1 && (← lastByte d) == 47 then do
      let s ← asStr (← Copy.mkStringFrom (← Console.strData d) (n - 1))
      let _ ← Console.keepStr d
      pure s
    else pure d
  if (← lastByte s) == 47 then return s else return s ++ "/"

def tempChar (v : UInt8) : Char :=
  let i := (v % 62).toNat
  if i < 26 then Char.ofNat (97 + i) else if i < 52 then Char.ofNat (39 + i) else Char.ofNat (i - 4)

def tempChars (p i : USize) (s : String) : BaseIO String := do
  if _h : i == 6 then return s
  tempChars p (i + 1) (s.push (tempChar (← Mem.ioLoad8 p i)))
termination_by (6 - i).toNat

def tempName (base : String) : IO String := do
  let b ← getRandomBytes 6
  let s ← tempChars (← Console.baData b) 0 (base ++ "tmp.XX")
  let _ ← Console.keepBa b
  return s

def tempCreate (base : String) (dir : Bool) (k : Nat) : IO String := do
  let p ← tempName base
  let e ← if dir then dirCreatePrivate p else fileOpen p (FileMode.read ||| FileMode.write ||| FileMode.create ||| FileMode.exclusive ||| FileMode.priv)
  if e != 0 then
    if _h : e.toUInt32 == ErrKind.alreadyExists.code && k + 1 < 238328 then tempCreate base dir (k + 1) else fail e
  else return p
termination_by 238328 - k

def createTempFile : IO (Handle × System.FilePath) := do
  let p ← tempCreate (← tmpBase) false 0
  match ← hNew (← slot 1) (Hnd.Flag.read ||| Hnd.Flag.write) 4096 with
  | some h => return (h, ⟨p⟩)
  | none => throw (.userError "IO.FS.createTempFile: no handle")

def createTempDir : IO System.FilePath := do return ⟨← tempCreate (← tmpBase) true 0⟩

def writeOut (h : @& Handle) : BaseIO UInt64 := do
  if (← hGet h Hnd.wlen) != 0 then hDrain h else return 0

def unread (h : @& Handle) : BaseIO UInt64 := do
  let rp ← hGet h Hnd.rpos
  let rl ← hGet h Hnd.rlen
  if rl > rp then
    let e ← hSeek h (-((rl - rp).toInt64)) 1
    if e != 0 then return (if e.toUInt32 == ErrKind.unsupported.code then 0 else e)
  hSet h Hnd.rpos 0
  hSet h Hnd.rlen 0
  return 0

def clearEof (h : @& Handle) : BaseIO Unit := do hSet h Hnd.flags ((← hGet h Hnd.flags) &&& ~~~Hnd.Flag.eof)

def fill (h : @& Handle) : BaseIO UInt64 := do
  let e ← hFill h
  if e != 0 then return e
  if (← hGet h Hnd.rlen) == 0 then hSet h Hnd.flags ((← hGet h Hnd.flags) ||| Hnd.Flag.eof)
  return 0

def findNl (h : @& Handle) (i end_ : USize) : BaseIO USize := do
  if _hi : i < end_ then (if (← hByte h i) == 10 then return i else findNl h (i + 1) end_) else return end_
termination_by (end_ - i).toNat

partial def getLineAux (h : @& Handle) (acc : ByteArray) : IO String := do
  let rp ← hGet h Hnd.rpos
  let rl ← hGet h Hnd.rlen
  if rp == rl then
    if (← hGet h Hnd.flags) &&& Hnd.Flag.eof != 0 then
      clearEof h
      return ← strFromBytes acc 0 acc.size.toUSize
    let e ← fill h
    check e
    getLineAux h acc
  else
    let i ← findNl h rp.toUSize rl.toUSize
    let found := i.toUInt64 < rl
    let n := if found then i + 1 - rp.toUSize else rl.toUSize - rp.toUSize
    if acc.size == 0 && found then
      let s ← hOutStr h rp.toUSize n
      hSet h Hnd.rpos (rp + n.toUInt64)
      return s
    else
      let acc := acc ++ (← hOutBa h rp.toUSize n)
      hSet h Hnd.rpos (rp + n.toUInt64)
      if found then return ← strFromBytes acc 0 acc.size.toUSize else getLineAux h acc

def getLine (h : @& Handle) : IO String := locked h do
  let e ← writeOut h
  check e
  getLineAux h ByteArray.empty

def takeBuffered (h : @& Handle) (b : ByteArray) (off n : USize) : BaseIO (ByteArray × USize) := do
  let rp ← hGet h Hnd.rpos
  let rl ← hGet h Hnd.rlen
  let k := min (rl - rp).toUSize n
  if k == 0 then return (b, 0)
  let b ← hOutTo h rp.toUSize b off k
  hSet h Hnd.rpos (rp + k.toUInt64)
  return (b, k)

partial def readAux (h : @& Handle) (cap : USize) (b : ByteArray) (off n : USize) (got : USize) : IO (ByteArray × USize) := do
  if n == 0 then return (b, got)
  let (b, k) ← takeBuffered h b off n
  if k != 0 then readAux h cap b (off + k) (n - k) (got + k) else
  if (← hGet h Hnd.flags) &&& Hnd.Flag.eof != 0 then return (b, got)
  if n ≥ cap then
    let b ← hReadInto h b off n
    let e ← slot 0
    if e != 0 then
      if got == 0 then fail e else return (b, got)
    else
      let r := (← slot 1).toUSize
      if r == 0 then hSet h Hnd.flags ((← hGet h Hnd.flags) ||| Hnd.Flag.eof)
      readAux h cap b (off + r) (n - r) (got + r)
  else
    let e ← fill h
    if e != 0 then
      if got == 0 then fail e else return (b, got)
    else readAux h cap b off n got

def read (h : @& Handle) (n : USize) : IO ByteArray := locked h do
  let e ← writeOut h
  check e
  if n.toNat > 2 ^ 48 then throw (.resourceExhausted none Errno.nomem "not enough memory")
  let b ← baNew n
  if n == 0 then return b
  let (b, got) ← readAux h (← hGet h Hnd.cap).toUSize b 0 n 0
  if got == 0 then clearEof h
  baSetSize b got

def lastNlOf (byteAt : USize → BaseIO UInt8) (n : USize) : BaseIO USize := do
  if _h : n == 0 then return 0
  if (← byteAt (n - 1)) == 10 then return n
  lastNlOf byteAt (n - 1)
termination_by n.toNat

def firstNlOf (byteAt : USize → BaseIO UInt8) (i n : USize) : BaseIO {r : USize // r = 0 ∨ (n - r).toNat < (n - i).toNat} := do
  if h : i == n then return ⟨0, .inl rfl⟩ else
  if (← byteAt i) == 10 then return ⟨i + 1, .inr (HplRt.usize_sub_succ_lt h)⟩
  let ⟨r, hr⟩ ← firstNlOf byteAt (i + 1) n
  return ⟨r, hr.imp id fun hr => Nat.lt_trans hr (HplRt.usize_sub_succ_lt h)⟩
termination_by (n - i).toNat

def linesOut (h : @& Handle) (put : USize → USize → BaseIO Unit) (byteAt : USize → BaseIO UInt8) (i n : USize) : IO Unit := do
  let ⟨j, _hj⟩ ← firstNlOf byteAt i n
  if _h : j == 0 then put i (n - i); return
  put i (j - i)
  let e ← hDrain h
  check e
  linesOut h put byteAt j n
termination_by (n - i).toNat
decreasing_by exact HplRt.or_ne_zero _hj _h

@[inline] def writeBlock (h : @& Handle) (n : USize) (put : USize → USize → BaseIO Unit) (direct : USize → USize → BaseIO UInt64)
    (rest : USize → IO Unit) : IO Unit := do
  let w ← hGet h Hnd.wlen
  let cap ← hGet h Hnd.cap
  if n.toUInt64 ≤ cap - w then put 0 n
  else
    let room := (cap - w).toUSize
    put 0 room
    let e ← hDrain h
    check e
    let more := n - room
    let d := more - more % cap.toUSize
    if d > 0 then
      let e ← direct room d
      check e
    rest (room + d)

@[inline] def writeWith (h : @& Handle) (n : USize) (put : USize → USize → BaseIO Unit) (direct : USize → USize → BaseIO UInt64)
    (byteAt : USize → BaseIO UInt8) : IO Unit := do
  if n == 0 then return
  let fl ← hGet h Hnd.flags
  if fl &&& Hnd.Flag.write == 0 then
    let e ← direct 0 n
    check e
    return
  if fl &&& (Hnd.Flag.read ||| Hnd.Flag.tty) == 0 then writeBlock h n put direct (fun i => put i (n - i)) else
  if fl &&& Hnd.Flag.read != 0 then
    let e ← unread h
    check e
  if fl &&& Hnd.Flag.tty == 0 then writeBlock h n put direct (fun i => put i (n - i)) else
  let w ← hGet h Hnd.wlen
  let cap ← hGet h Hnd.cap
  if n.toUInt64 ≤ cap - w then
    let k ← lastNlOf byteAt n
    if k == 0 then put 0 n else
    put 0 k
    let e ← hDrain h
    check e
    put k (n - k)
  else writeBlock h n put direct (fun i => linesOut h put byteAt i n)

def handleWrite (h : @& Handle) (b : @& ByteArray) : IO Unit := locked h <|
  writeWith h b.size.toUSize (fun off n => hPutBa h b off n) (fun off n => hWriteBa h b off n) (fun i => baByte b i)

def handlePutStr (h : @& Handle) (s : @& String) : IO Unit := locked h <|
  writeWith h s.utf8ByteSize.toUSize (fun off n => hPutStr h s off n) (fun off n => hWriteStr h s off n) (fun i => strByte s i)

def flush (h : @& Handle) : IO Unit := locked h do
  let e ← if (← hGet h Hnd.wlen) != 0 then hDrain h else unread h
  check e

def rewind (h : @& Handle) : IO Unit := locked h do
  let e ← writeOut h
  check e
  hSet h Hnd.rpos 0
  hSet h Hnd.rlen 0
  let e ← hSeek h 0 0
  check e
  clearEof h

def truncate (h : @& Handle) : IO Unit := locked h do
  let e ← hSeek h 0 1
  check e
  let pos ← slot 1
  let e ← hTruncate h (pos - ((← hGet h Hnd.rlen) - (← hGet h Hnd.rpos)) + (← hGet h Hnd.wlen))
  check e

def isEof (h : @& Handle) : BaseIO Bool := do
  let _ ← hAcquire h
  let f ← hGet h Hnd.flags
  let _ ← hRelease h
  return f &&& Hnd.Flag.eof != 0
def isTty (h : @& Handle) : BaseIO Bool := hIsTty h

def lock (h : @& Handle) (exclusive : Bool) : IO Unit := do
  let e ← hLock h exclusive true
  check e

def tryLock (h : @& Handle) (exclusive : Bool) : IO Bool := do
  let e ← hLock h exclusive false
  check e
  return (← slot 1) != 0

def unlock (h : @& Handle) : IO Unit := do
  let e ← hUnlock h
  check e

@[extern "hpl_mem_std_in"] opaque stdinWords : BaseIO USize

def handleStream (h : Handle) : IO.FS.Stream where
  flush := flush h
  read := read h
  write := handleWrite h
  getLine := getLine h
  putStr := handlePutStr h
  isTty := isTty h

@[noinline] def stdinMake (a : USize) : BaseIO IO.FS.Stream := do
  let c := a + w
  let _ ← Once.lock (c + Once.oLock)
  if (← Once.load32 (c + Once.oState)) != 1 then
    if let some h ← hNew 0 Hnd.Flag.read 4096 then
      let s ← Console.stdAddr (handleStream h)
      let _ ← Once.markPersistent s
      let _ ← Mem.store a s
      let _ ← Once.store32 (c + Once.oState) 1
  let _ ← Once.store32 (c + Once.oLock) 0
  Console.asStream (← Mem.load a)

def stdinDefault : BaseIO IO.FS.Stream := do
  let a ← stdinWords
  if (← Once.load32 (a + w + Once.oState)) == 1 then Console.asStream (← Mem.load a) else stdinMake a

def getStdin : BaseIO IO.FS.Stream := Console.getStd 0 stdinDefault

def setStdin (s : IO.FS.Stream) : BaseIO IO.FS.Stream := Console.setStd 0 stdinDefault s

def getStdinIO : BaseIO USize := do Console.stdAddr (← getStdin)

def setStdinIO (s : USize) : BaseIO USize := do Console.stdAddr (← setStdin (← Console.asStream s))

end HplRt.IO
