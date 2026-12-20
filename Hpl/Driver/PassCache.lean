module

public import Hpl.Spec.PassCache
public import Hpl.Pass.PassTypes
public import Hpl.Pass.PassM
public import Lean.CoreM
import Gear.Cache
import Hpl.Front.IRKey
public import Hpl.Back.EmitC.View
import Hpl.Front.KeyJson
public import Hpl.Back.C
public import Hpl.Back.EmitC.Chunks
public import Hpl.Front.Closed
public import Gear.Codec
import Hpl.Back.CCodec
import Gear.Codec.Derive
open Gear

public section

namespace Hpl.PassCache
open Lean

@[specialize] private def declNames (add : NameSet → Name → NameSet) (s : NameSet) (d : Decl) : NameSet :=
  let s := d.collectRefNames s add (fun _ => false)
  (d.madeAs .hpl).elim s (add s)

def names (p : Program) : NameSet := Id.run do
  let mut s : NameSet := {}
  for d in p.decls do s := declNames addNameAndPrefixes s d
  for e in p.exts do s := addNameAndPrefixes s e.name
  for c in p.callbacks do s := addNameAndPrefixes s c.fn
  return s

def preNames (pre : Driver.Pre) (s : NameSet) : NameSet := Id.run do
  let mut s := s
  for e in pre.supplied do s := addNameAndPrefixes s e.name
  for d in pre.bakeAux do s := declNames addNameAndPrefixes s d
  for (n, b) in pre.refinedBase ++ pre.lateCopies ++ pre.csimpAlternatives ++ pre.csimpCopies ++ pre.csimpMade do
    s := addNameAndPrefixes (addNameAndPrefixes s n) b
  for (n, copies) in pre.lateInstCopies do
    s := addNameAndPrefixes s n
    for (c, _) in copies do s := addNameAndPrefixes s c
  return s

def outputReads (p0 : Program) (pre : Driver.Pre) (backend : EmitC.Backend) (source : Name → Bool)
    (bases : NameSet) (joins : Array Name) (edges : Bool) : Reads := Id.run do
  let p := backend.prog
  let inputs := (p0.exts ++ pre.supplied).foldl (·.insert ·.name) ({} : NameSet)
  let refined := Std.HashMap.ofList pre.refinedBase
  let mut reads : NameSet := p.callbacks.foldl (·.insert ·.fn) {}
  let mut made : NameSet := {}
  let mut calls : NameSet := {}
  for e in p.exts do
    reads := (reads.insert e.name).insert (refined.getD e.name e.name)
    if edges then calls := calls.insert e.name
    unless inputs.contains e.name do made := made.insert e.name
  for refs in backend.decls do
    let d := refs.input.decl
    reads := refs.symbols.foldl NameSet.insert reads
    if edges && d.baked.isNone then calls := refs.paps.foldl (·.insert ·.1) calls
    if !d.made.isEmpty then
      made := made.insert d.name
      for (b, _) in d.made.dropLast do made := made.insert b
    made := refs.entries.foldl NameSet.insert made
  let generated := made.toArray.filterMap fun n => do
    guard (reads.contains n && !source n)
    let root := (p.decl? n).map (·.origin)
    return (n, (root.filter source).getD .anonymous)
  return { generated, reads := reads.toArray.qsort Name.quickLt, names := p.decls.toArray.map (·.name),
           bases := bases.toArray, joins, edges := calls.toArray }

def hashDecl (d : Decl) : UInt64 := hash d

structure Value where
  unit : C.CUnit
  plan : Option EmitC.Chunk.Plan := none
  notes : List Unbox.Note
  abiConversions : Array String := #[]
  hpli : String
  names : Array Name
  generated : Array (Name × Name)
  hasOutput : Bool
  entry? : Option Name := none
  reads : Array Name := #[]
  bases : Array Name := #[]
  joins : Array Name := #[]
  copies : Array Name := #[]
  links : Array (String × Name) := #[]
  openRecs : Option (Array Closed.Rec) := none
  edges : Array Name := #[]

def Value.made (v : Value) : Array Name := v.generated.map (·.1)

def Value.asked (v : Value) : Reads := { generated := v.generated, reads := v.reads, names := v.names, bases := v.bases, joins := v.joins, edges := v.edges }


end Hpl.PassCache

namespace Hpl.Closed
open Gear.Codec
derive_codec Rec
end Hpl.Closed

namespace Hpl.Codec
open Gear.Codec
open Hpl.Codec.CTree
derive_codec Unbox.Dir Unbox.Origin Unbox.Note.Kind Unbox.Note PassCache.Value
end Hpl.Codec

namespace Hpl.PassCache
open Lean

private def Reads.json (r : Reads) : Json :=
  let generated := r.generated.map fun (n, b) => Json.arr #[KeyJson.name n, KeyJson.name b]
  Json.mkObj [("generated", Json.arr generated), ("reads", Json.arr (r.reads.map KeyJson.name)), ("names", Json.arr (r.names.map KeyJson.name)),
    ("bases", Json.arr (r.bases.map KeyJson.name)), ("joins", Json.arr (r.joins.map KeyJson.name)), ("edges", Json.arr (r.edges.map KeyJson.name))]

private def readsOf? (j : Json) : Option Reads := do
  let ns (f : String) : Option (Array Name) := do
    let a ← (j.getObjVal? f).toOption
    let xs ← a.getArr?.toOption
    xs.mapM KeyJson.nameOf?
  let pairs ← (j.getObjVal? "generated").toOption
  let generated ← (← pairs.getArr?.toOption).mapM fun pair => do
    let #[n, b] ← pair.getArr?.toOption | none
    return (← KeyJson.nameOf? n, ← KeyJson.nameOf? b)
  return { generated, reads := ← ns "reads", names := ← ns "names", bases := ← ns "bases", joins := ← ns "joins", edges := ← ns "edges" }

def path (dir : System.FilePath) (m : Name) : System.FilePath := dir / s!"{m}.passcache"

def bytes (j : Json) : ByteArray := j.compress.toUTF8

def hitOf (k e : ByteArray) (ask : Reads → Json) : Option Value := do
  let (r, _) ← (Cache.hit? k e).bind Cache.unpair
  let rs ← (String.fromUTF8? r).bind (fun s => (Json.parse s).toOption) |>.bind readsOf?
  let vb ← Cache.hit2? k (fun _ => bytes (ask rs)) e
  Codec.decode vb

def entryOf (k : ByteArray) (v : Value) (a : Json) : ByteArray := Cache.entry2 k (bytes v.asked.json) (bytes a) (Codec.encode v)

def Value.same (w v : Value) : Bool := Codec.encode w == Codec.encode v

def fnPath (dir : System.FilePath) (m : Name) : System.FilePath := dir / s!"{m}.fncache"

def bundle (ident : String) (fn : ByteArray) : ByteArray :=
  Cache.entry (Codec.encode (ident, hash fn)) fn

def unbundle (ident : String) (file : ByteArray) : Option ByteArray := do
  let (key, b) ← Cache.unpair file
  guard (key == Codec.encode (ident, hash b))
  return b

def fnEntry (outer : ByteArray) (es : Array (ByteArray × ByteArray)) : ByteArray :=
  Cache.entry outer (Cache.parts es)

end Hpl.PassCache
