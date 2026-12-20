module

public import Hpl.Check.OracleOpts
public import Hpl.Check.OracleVerdict
import Hpl.Pass.Codec
public import Hpl.Base.Options
public import Hpl.Front.Fresh
import Gear.CText
import Gear.Cache
import Hpl.Base.Frontend
import Hpl.Front.KeyJson
public import Hpl.Front.Import.Program
public import Hpl.Back.LeanSide
public import Hpl.Check.OracleGen
import Hpl.Driver.Driver.Stages
import Lean.Elab.Frontend
open Gear

public section

open Lean Compiler.LCNF Meta

namespace Hpl.Oracle
open Interp

open Hpl.KeyJson in
def inpJson (inp : Import.ImportIn) : Json :=
  let pairs (m : Std.HashMap Name Name) := KeyJson.bag (m.toArray.map fun (k, v) => Json.arr #[KeyJson.name k, KeyJson.name v])
  let skips (xs : Array (Name × String)) := Json.arr (xs.map fun (n, s) => Json.arr #[KeyJson.name n, s])
  let s := inp.subst
  Json.arr #[toJson (toString (inp.cx.cfg.toOptions {})), KeyJson.bag (inp.hpl.toArray.map KeyJson.name),
    KeyJson.bag (inp.exports.toArray.map fun (k, v) => Json.arr #[k, KeyJson.name v]), pairs inp.outs,
    pairs s.csimpCopies, pairs s.csimpMade, Json.arr (s.csimpLoops.map KeyJson.name), skips s.csimpSkip, skips s.cloneSkip]

open Hpl.KeyJson in
private def fieldInfoJson : CtorFieldInfo → Json
  | .erased => "erased"
  | .void => "void"
  | .object i t => Json.arr #["object", i, KeyJson.expr t]
  | .usize i => Json.arr #["usize", i]
  | .scalar sz off t => Json.arr #["scalar", sz, off, KeyJson.expr t]
  | .spilled d i t => Json.arr #["spilled", d, i, KeyJson.expr t]

open Hpl.KeyJson in
def genJson (F : GenFacts) : Json :=
  let q {α : Type} (f : α → Json) : Except String α → Json := fun
    | .ok a => Json.arr #[f a]
    | .error e => Json.str e
  let oex (e : Option Lean.Expr) : Json := toJson (e.map KeyJson.expr)
  Json.arr #[
    KeyJson.bag (F.ty.toArray.map fun (t, v) => Json.arr #[KeyJson.expr t, q toJson v]),
    KeyJson.bag (F.trivial.toArray.map fun (c, v) => Json.arr #[KeyJson.name c, q (fun o => toJson (o.map fun (n, i) => Json.arr #[KeyJson.name n, i])) v]),
    KeyJson.bag (F.ind.toArray.map fun (c, v) => Json.arr #[KeyJson.name c, toJson (v.map fun (cs, ok) => Json.arr #[Json.arr (cs.toArray.map KeyJson.name), ok])]),
    KeyJson.bag (F.fields.toArray.map fun ((t, c), v) => Json.arr #[KeyJson.expr t, KeyJson.name c, q (fun o => toJson (o.map fun fs => Json.arr (fs.map KeyJson.expr))) v]),
    KeyJson.bag (F.layout.toArray.map fun (c, v) => Json.arr #[KeyJson.name c, q (fun l => Json.arr #[toJson s!"{repr l.ctorInfo}", Json.arr (l.fieldInfo.map fieldInfoJson)]) v]),
    KeyJson.bag (F.hints.toArray.map fun ((b, c, n), hs) => Json.arr #[oex b, KeyJson.name c, n, Json.arr (hs.map oex)])]

open Hpl.KeyJson in
def keyParts (io : Hpl.Io.Ctx) (arts : NameMap ImportArtifacts) (file : String) (o : Opts) (code : UInt64) (snaps : Snapshots)
    (r : References) (ci : CaseInputs) : CoreM (Array (String × ByteArray)) := do
  let { p0, inp, stages, facts, inputs, hide, .. } := snaps
  let env ← getEnv
  let mods := env.header.moduleNames
  let bytes (j : Json) : ByteArray := j.compress.toUTF8
  let strs (m : Std.HashMap String String) := KeyJson.bag (m.toArray.map fun (k, v) => Json.arr #[k, v])
  let byName {β : Type} (m : Std.HashMap Name β) : Array (Name × β) := m.toArray.qsort (·.1.lt ·.1)
  let decls (m : Std.HashMap Name Decl) : Json := Json.arr (byName m |>.map (toJson ·.2))
  let mut ps : Array (String × ByteArray) := #[("code", (CText.hex16 code).toUTF8), ("toolchain", s!"{Lean.githash} {Lean.versionString}".toUTF8),
    ("file", ← io.readBinFile file), ("setup", o.setup.toUTF8), ("imports", bytes (Json.arr (mods.map KeyJson.name)))]
  for m in mods do
    unless [`Init, `Std, `Lean, `Lake].contains m.getRoot do
      let file ← match (arts.find? m).bind (·.olean?) with
        | some path => pure path
        | none => do
          let some path ← io.findOLean? m | throwError "leaner: cannot find imported module {m}"
          pure path
      ps := ps.push (s!"import:{m}", ← io.readBinFile file)
  ps := ps ++ #[("opts", bytes (Json.arr #[o.cases, toJson o.seed, o.steps, o.json, toJson o.plant, toJson o.mainArgs, toJson o.only, o.noRoots,
      o.threads, o.castCheck, o.noBake, o.typed])), ("cfg", (toString (o.cfg.front.toOptions {})).toUTF8), ("input", bytes (toJson p0)),
    ("facts", Codec.encode facts), ("pre", Codec.encode inputs),
    ("hide", bytes (Json.arr #[strs hide.fwd, strs hide.back, KeyJson.bag (hide.src.toArray.map KeyJson.name)])),
    ("inp", bytes (inpJson inp)),
    ("reference", bytes (Json.arr #[decls r.aux, Json.arr (byName r.exts |>.map (toJson ·.2)), Json.arr (byName r.prims |>.map (KeyJson.name ·.1)),
      Json.arr (r.hid.map KeyJson.name), decls r.hidAux, Json.arr (byName r.hidPrims |>.map (KeyJson.name ·.1))])),
    ("cases", bytes (Json.arr #[Json.arr (ci.roots.map KeyJson.name), toJson (toString (repr ci.cases)), genJson ci.gen,
      KeyJson.bag (ci.clo.toArray.map fun (n, ps) => Json.arr #[KeyJson.name n, toJson (ps.map fun l => Json.arr (l.toArray.map fun (t, b) => Json.arr #[KeyJson.expr t, toJson (b.map KeyJson.expr)]))])]))]
  if let some stock := r.stock then
    ps := ps.push ("stock", bytes (Json.arr #[decls stock.decls, Json.arr (byName stock.exts |>.map (toJson ·.2)),
      Json.arr (byName stock.prims |>.map (KeyJson.name ·.1)), KeyJson.bag (stock.adts.toArray.map (toJson ·.2)),
      Json.arr (byName stock.why |>.map fun (n, w) => Json.arr #[KeyJson.name n, w])]))
  for s in stages do
    ps := ps.push (s!"stage:{s.name}", bytes (Json.arr #[toJson s.role, s.phase.counted, s.phase.intWord, s.phase.facts, s.phase.narrowed, toJson s.prog]))
  return ps

def keyBytes (ps : Array (String × ByteArray)) : ByteArray := Cache.parts (ps.map fun (n, x) => (n.toUTF8, x))

def blobName (x : ByteArray) : String := s!"{CText.hex16 (hash x)}-{x.size}"

def putBlob (blobs : System.FilePath) (x : ByteArray) : IO String := do
  for i in [0:8] do
    let f := if i == 0 then blobName x else s!"{blobName x}.{i}"
    match ← Hpl.Io.readBinCache? (blobs / f) with
    | some b => if b == x then return f
    | none => Hpl.Io.writeBlob (blobs / f) x; return f
  return blobName x

def unref (blobs : System.FilePath) (refs : ByteArray) : IO (Option ByteArray) := do
  let mut ps : Array (ByteArray × ByteArray) := #[]
  for it in Cache.items refs do
    let some (n, r) := Cache.unpair it | return none
    if r.size == 0 then return none
    let rest := r.extract 1 r.size
    if r.get! 0 == 'i'.toUInt8 then ps := ps.push (n, rest)
    else if r.get! 0 == 'b'.toUInt8 then
      let some f := String.fromUTF8? rest | return none
      let some b ← Hpl.Io.readBinCache? (blobs / f) | return none
      ps := ps.push (n, b)
    else return none
  return some (Cache.parts ps)

def checkRecord (log : Option String) (line : String) : IO Unit := do
  (← IO.getStdout).flush
  IO.eprintln line
  if let some f := log.filter (· != "") then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn line

end Hpl.Oracle
