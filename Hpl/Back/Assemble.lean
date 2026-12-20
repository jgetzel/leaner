module

public import Gear.Codec
public import Hpl.Back.Live
public import Hpl.Back.RtC
public import Hpl.Back.C
public import Hpl.Back.EmitC.Chunks
public import Hpl.Back.Units
import Hpl.Back.CCodec
import Hpl.Front.PrimSym
import Gear.CText
import Gear.Codec.Derive
open Gear

public section

namespace Hpl.Assemble

structure Ours where
  unit : C.CUnit
  plan : Option EmitC.Chunk.Plan := none
  start : List C.Top := []
  copies : Array Lean.Name := #[]
  sfx : String := ""
  deriving Inhabited

private def Ours.map (o : Ours) (fixed : C.CUnit → Array String) (rest : C.CUnit → Array String) : Std.HashSet String :=
  let chunk : Std.HashMap String String := match o.plan with
    | some p => p.names.foldl (fun m (s, n, _) => m.insert s n) {}
    | none => {}
  let f := (fixed o.unit).foldl (fun s x => s.insert x) {}
  (rest o.unit).foldl (fun s x => s.insert (chunk.getD x x)) f

private def fixedTops (u : C.CUnit) : List C.Top := u.head ++ (if u.objs.isSome then (u.decls.toList.filter (·.objEntry)).flatMap (fun o => o.protos.map .item ++ o.all.map .item) ++ u.objs.getD [] else [])

private def restTops (u : C.CUnit) : List C.Top :=
  let ours := u.ours
  u.tyDefs.flatten ++ u.ffi ++ u.types ++ ours.flatMap (·.protos.map .item) ++ u.glue.flatMap (·.2) ++ ours.flatMap (·.all.map .item) ++ u.tail

def Ours.leanIdents (o : Ours) : Std.HashSet String :=
  let ids (ts : C.CUnit → List C.Top) (u : C.CUnit) : Array String := (ts u).foldl (fun a t => a ++ (t.ids.filter CText.isLeanSym)) #[]
  (o.map (ids fixedTops) (ids restTops)).filter CText.isLeanSym

def Ours.refs (o : Ours) : Std.HashSet String :=
  let refs (ts : C.CUnit → List C.Top) (u : C.CUnit) : Array String := (ts u).foldl (fun a t => a ++ t.refs) #[]
  o.map (refs fixedTops) (refs restTops)

private def headSplit (u : C.CUnit) : List C.Top × List C.Top :=
  let pre := u.head.takeWhile fun t => !(t matches .include "lean/lean.h")
  (pre, u.head.drop pre.length)

structure Rt where
  pre : List Live.Piece
  rtc : RtC.Cfg
  main : Bool := false
  launch : Option (List C.Top × Lean.Name) := none
  deriving Inhabited

private def headPieces (rt : Option (List Live.Piece × List C.Top)) (pre : String) (u : C.CUnit) : List Live.Piece :=
  let mp : List Live.Piece := if pre.isEmpty then [] else [.text pre]
  match rt, headSplit u with
  | some (p, r), (a, inc :: rest) => mp ++ p ++ [.tops (a ++ inc :: r ++ rest)]
  | some (p, _), _ => mp ++ p ++ [.tops u.head]
  | none, _ => mp ++ [.tops u.head]

private def providerBodies (u app : C.CUnit) (init launch : List C.Top) (uncaught : Lean.Name) :
    List C.Top × List C.Top :=
  let (common, groups) := EmitC.itemGroups u (fun _ => true)
  let glue := groups.flatten
  let obj := EmitC.objTops u
  let roots := u.head ++ glue ++ obj ++ (u.ours.filter (·.name == uncaught)).flatMap (·.protos.map (.item ·))
  let common := common.toArray
  let bodies := u.ours.toArray.map (·.parts.toList.flatten)
  let selected := Units.dependencies (common ++ bodies) roots
  let fixed := (common.zip selected).toList.flatMap fun (ts, on) => if on then ts else []
  let (rt, user) := (bodies.zip (selected.extract common.size selected.size)).toList.partition fun (ts, on) => on && ts.any (!·.items.isEmpty)
  let fixed := fixed ++ glue ++ obj ++ rt.flatMap (·.1) ++ launch
  let rest := (EmitC.itemGroups app (fun _ => true)).1.flatten ++ EmitC.objTops app ++ user.flatMap (·.1) ++ app.tail ++ init
  (fixed, rest)

def Ours.pieces (o : Ours) (k : Option C.LinkCfg) (rt : Option Rt := none) (mainPre : String := "") : Array (List Live.Piece) :=
  let unitAt (f : C.LinkCfg → C.LinkCfg) : C.CUnit := match k with
    | some k => o.unit.resolve (f k)
    | none => o.unit
  let rtAt (main chunked : Bool) := rt.map fun r => (r.pre, RtC.tops { r.rtc with main, chunked })
  let main := rt.any (·.main)
  let start : Live.Piece := .tops o.start
  match o.plan with
  | none =>
    let u := unitAt id
    let head := headPieces (rtAt main false) mainPre u
    match rt.bind (·.launch) with
    | none => #[head ++ [.tops (EmitC.bodyTops u), start]]
    | some (launch, uncaught) =>
      let app := unitAt ({ · with rtMain := false })
      let (fixed, rest) := providerBodies u app o.start launch uncaught
      #[head ++ [.tops fixed], headPieces (rtAt false false) "" app ++ [.tops rest]]
  | some p =>
    let m := unitAt ({ · with mainModule := false })
    let u := unitAt ({ · with rtMain := false })
    let fixed := headPieces (rtAt false false) "" u ++ [.tops (EmitC.objTops u)]
    #[headPieces (rtAt main true) mainPre m ++ [.tops (EmitC.objTops m), start]] ++ (EmitC.Chunk.print p u).map (fixed ++ [.tops ·])

def Ours.texts (o : Ours) (k : Option C.LinkCfg) (rt : Option Rt := none) (mainPre : String := "") : Array String :=
  (o.pieces k rt mainPre).map Live.print

def Ours.units (o : Ours) (k : C.LinkCfg) (rt : Option Rt) : Units.Plan :=
  if o.plan.isSome then {} else
  let rtAt := rt.map fun r => (r.pre, RtC.tops { r.rtc with main := r.main, chunked := false })
  Units.plan (o.copies.foldl (·.insert ·) {}) o.sfx (headPieces rtAt "" (o.unit.resolve { k with rtMain := false })) (o.unit.resolve k)

structure In where
  ours : Ours
  units : Bool := false
  link : C.LinkCfg := {}
  rt : Option Rt := none
  mainPre : String := ""
  bignum : Option String := none
  live : Live.Cfg := {}
  alloc : List Live.Piece := []
  deriving Inhabited

def In.chunked (a : In) : Bool := a.ours.plan.isSome || a.rt.any (·.launch.isSome)

structure UnitFiles where
  head : String × ByteArray
  units : Array (String × ByteArray)

structure Artifact where
  main : ByteArray
  parts : Array ByteArray := #[]
  units : Option UnitFiles := none
  deriving Inhabited

structure Out where
  artifact : Thunk Artifact
  live : Std.HashSet String := {}
  defs : Thunk (Array Live.Def) := .pure #[]
  deriving Inhabited

private def render (chunked : Bool) (kept : Array (List Live.Piece)) (head : String) (units : Array Units.Unit) : Artifact :=
  let main := (Live.print (kept[0]?.getD [])).toUTF8
  if chunked then
    { main, parts := (kept.extract 1 kept.size).map fun ps => (Live.print ps).toUTF8 }
  else
    let names := (kept[0]?.getD []).foldl (fun a pc => match pc with
      | .tops ts => ts.foldl (fun a t => a ++ t.names) a
      | .text _ ds rs => a ++ ds.toArray ++ rs.toArray) #[]
    let units := Units.live names units
    if units.isEmpty then { main } else
    { main, units := some { head := (CText.hex16 (hash head), head.toUTF8), units := units.map fun u => (u.hash, u.text.toUTF8) } }

def run (a : In) : Out :=
  let p := if a.units then a.ours.units a.link a.rt else {}
  let ours := { a.ours with unit := p.apply a.ours.unit }
  let outs := ours.pieces (some a.link) a.rt a.mainPre
  let outs := if p.names.isEmpty then outs else outs.map (·.map (Live.Piece.ren (.syms p.names)))
  let outs := match p.forwards with
    | [] => outs
    | fs => outs.modify 0 (· ++ [Live.Piece.tops (fs.map (C.Top.item ·))])
  let outs := match a.bignum with
    | some s => outs.map (Live.Piece.text (Prim.bignumMacros s) :: ·)
    | none => outs
  let outs := outs.modify 0 (· ++ a.alloc)
  let gone := p.dropped.foldl (·.insert ·) p.moved
  let moved : List C.Top := a.ours.unit.decls.toList.flatMap fun o => if gone.contains o.name then o.items.map (C.Top.item ·) else []
  let extra := if moved.isEmpty then #[] else #[[Live.Piece.ren (.syms p.names) (.tops moved)]]
  let chunked := a.chunked
  let cfg := a.live
  let share := if a.rt.any (·.launch.isSome) then some ours.sfx else none
  let (live, kept) := Live.runPieces cfg Live.Hdr.table outs chunked extra share
  let head := p.head
  let units := p.units
  { live, artifact := Thunk.mk fun _ => render chunked kept head units,
    defs := Thunk.mk fun _ => Live.defs cfg Live.Hdr.table (kept ++ extra) }

structure At where
  out : String
  artifact : Artifact
  hpli : String
  linkArgs : Option String
  deriving Inhabited

def At.writes (a : At) : Array (String × ByteArray) :=
  let f := System.FilePath.mk a.out
  let units := match a.artifact.units with
    | none => #[]
    | some u =>
      let (hh, header) := u.head
      let dir := f.withExtension "u"
      #[((dir / s!"{hh}.h").toString, header)] ++
      u.units.map (fun (h, b) => ((dir / s!"{h}.c").toString, b)) ++
        #[((f.withExtension "units").toString, (String.join ((hh :: u.units.toList.map (·.1)).map (· ++ "\n"))).toUTF8)]
  #[(a.out, a.artifact.main)] ++ a.artifact.parts.mapIdx (fun i b => ((f.withExtension s!"part{i+1}.c").toString, b)) ++ units ++
    #[((f.withExtension "hpli").toString, a.hpli.toUTF8)] ++
    (a.linkArgs.map fun t => ((f.withExtension "link").toString, t.toUTF8)).toArray

end Hpl.Assemble

namespace Hpl.Codec.RtCCodec
open Gear.Codec
derive_codec RtC.Alloc RtC.Cfg
end Hpl.Codec.RtCCodec

namespace Hpl.Codec
open Gear.Codec
open Hpl.Codec.CTree
derive_codec Live.Piece Live.Env Live.Cfg Assemble.Rt Assemble.Ours Assemble.In
end Hpl.Codec
