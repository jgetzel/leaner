import Lean.Data.Json
import Harness.Base

open Lean System Harness.Base

namespace Harness.OracleCacheGc

def u64At (b : ByteArray) (i : Nat) : Nat := (List.range 8).foldr (fun k acc => acc * 256 + (b.get! (i + k)).toNat) 0

def unpair (b : ByteArray) (i : Nat := 0) : Option (ByteArray × Nat) :=
  if b.size < i + 8 then none else
    let n := u64At b i
    if b.size < i + 8 + n then none else some (b.extract (i + 8) (i + 8 + n), i + 8 + n)

def refsOf (entry : ByteArray) : Array String := Id.run do
  let some (refs, _) := unpair entry | return #[]
  let mut out := #[]
  let mut i := 0
  while i < refs.size do
    let some (item, j) := unpair refs i | break
    i := j
    let some (_, k) := unpair item | continue
    let ref := item.extract k item.size
    if ref.size > 0 && ref.get! 0 == 'b'.toNat.toUInt8 then
      if let some s := String.fromUTF8? (ref.extract 1 ref.size) then out := out.push s
  return out

def secs (t : IO.FS.SystemTime) : Float := Float.ofInt t.sec + t.nsec.toNat.toFloat / 1e9

def ageOf (now : Float) (p : FilePath) : IO Float := return now - secs (← p.metadata).modified

def hexName (f : String) : Bool :=
  let ok (h : String) := h.length == 16 && h.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  (f.endsWith ".out" && ok (String.ofList (f.toList.take (f.length - 4)))) || (f.endsWith ".rc" && ok (String.ofList (f.toList.take (f.length - 3))))

def numOpt (args : List String) (k : String) (dflt : Float) : Option Float :=
  match args.find? (·.startsWith (k ++ "=")) with
  | none => some dflt
  | some a => match Json.parse (dropS (k.length + 1) a) with
    | .ok (.num n) => some n.toFloat
    | _ => none

def gc (d : FilePath) (minAge maxDays : Float) : IO String := do
  unless ← d.isDir do return "oracle-cache-gc\tentries=0\tblobs=0\tremoved=0\tbytes=0"
  let (h, tp) ← IO.FS.createTempFile
  h.flush
  let now := secs (← tp.metadata).modified
  IO.FS.removeFile tp
  let mut used : Array String := #[]
  let mut entries := 0
  let mut removed := 0
  for e in ← d.readDir do
    let f := e.fileName
    if ((f.endsWith ".entry" || f.endsWith ".last") && (← ageOf now e.path) > maxDays * 86400) || hexName f then
      IO.FS.removeFile e.path
      removed := removed + 1
    else if f.endsWith ".entry" then
      entries := entries + 1
      used := used ++ refsOf (← IO.FS.readBinFile e.path)
  let bd := d / "blobs"
  let mut blobs := 0
  if ← bd.isDir then
    for e in ← bd.readDir do
      if !used.contains e.fileName && (← ageOf now e.path) ≥ minAge then
        IO.FS.removeFile e.path
        removed := removed + 1
      else blobs := blobs + 1
  let mut size : Nat := 0
  for p in ← d.walkDir do
    unless ← p.isDir do size := size + (← p.metadata).byteSize.toNat
  return s!"oracle-cache-gc\tentries={entries}\tblobs={blobs}\tremoved={removed}\tbytes={size}"

def main (args : List String) : IO UInt32 := do
  let pos := args.filter (!·.startsWith "--")
  let known := args.filter fun a => a.startsWith "--min-age=" || a.startsWith "--max-days="
  match pos, numOpt args "--min-age" 3600, numOpt args "--max-days" 7 with
  | [d], some minAge, some maxDays =>
    if pos.length + known.length != args.length then
      IO.eprintln "usage: hpltest --oracle-cache-gc DIR [--min-age=SECONDS] [--max-days=DAYS]"
      return 2
    IO.println (← gc d minAge maxDays)
    return 0
  | _, _, _ =>
    IO.eprintln "usage: hpltest --oracle-cache-gc DIR [--min-age=SECONDS] [--max-days=DAYS]"
    return 2

end Harness.OracleCacheGc
