module

import Hpl.Driver.Driver.CScan
import Leaner.Annot.Ext
import Gear.CText
import Hpl.Back.Ffi
import Hpl.Back.RtStart
import Hpl.Back.Startup
public import Hpl.Base.Io
public import Hpl.Back.Rt
public import Hpl.Back.Live
public import Gear.Elf
public import Lean.CoreM
import Hpl.Front.Import.Rt

open Leaner
open Gear

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

def ffiInputs (io : Hpl.Io.Ctx) (toolRead : Hpl.Io.ToolRead) (paths : Array String) : CoreM (Array (Array Elf.Obj × Bool)) := do
  let mut inputs : Array (Array Elf.Obj × Bool) := #[]
  for p in paths do
    let b ← match ← (io.readBinFile p).toBaseIO with
      | .ok b => pure b
      | .error e => throwError "leaner: --ffi {p}: {e}"
    match ← (Elf.read p b ofBitcode).run with
    | .ok r => inputs := inputs.push r
    | .error e => throwError "leaner: --ffi: {e}"
  return inputs
where
  ofBitcode (name : String) (b : ByteArray) : IO ByteArray := do
    let dir ← Hpl.Io.scratchDir
    let bc := dir / "in.bc"
    let o := dir / "out.o"
    let clang := io.sysroot / "bin" / "clang"
    try
      Hpl.Io.writeScratch bc b
      let out ← io.runTool toolRead clang #["-c", "-O0", "-x", "ir", bc.toString, "-o", o.toString]
      if out.exitCode != 0 then
        throw <| IO.userError s!"{name}: LLVM bitcode, and `{clang} -c -x ir` failed ({out.exitCode}): {(out.stderr.take 2000).toString}"
      Hpl.Io.readScratch o
    finally Hpl.Io.removeScratchDir dir

def progExterns : CoreM (Std.HashSet String) := do
  let env ← getEnv
  let mut out : Std.HashSet String := {}
  for i in [0:env.header.moduleNames.size] do
    if Startup.toolchain env.header.moduleNames[i]! then continue
    for (_, e) in externAttr.ext.getModuleEntries env i do
      for x in e.entries do
        match x with
        | .standard _ s => out := out.insert s
        | .inline _ pat =>
          for w in pat.split (fun c => !CText.idCharC c) do
            let w := w.toString
            if w.front.isAlpha || w.front == '_' then out := out.insert w
        | _ => pure ()
    for (_, s) in cFfiAttr.ext.getModuleEntries env i do out := out.insert s.toString
  return out

def ffiNeeds (objs : Array Elf.Obj) (own : Array Live.Def) (alloc : String → Bool) (names : Array Name) (hplIds : Std.HashSet String) :
    CoreM (Array Rt.Rec × List (String × Option String) × Array Rt.Rec) := do
  if objs.isEmpty then return (#[], [], #[])
  let ownDefs : Std.HashSet String := own.foldl (fun s d => if d.stat then s else s.insert d.name) {}
  let (tcExp, progExp) ← exportNames
  let ns := Ffi.needs objs fun s => ownDefs.contains s || alloc s || progExp.contains s
  let ren := RtStart.renames ++ RtStart.applyRenames
  let mut rs : Array Rt.Rec := #[]
  let mut ws : List (String × Option String) := []
  let mut wrs : Array Rt.Rec := #[]
  for n in ns do
    let wrec (a p : String) : Rt.Rec := { sym := n.sym, area := a, provider := p, users := n.users, ffi := true }
    if let some h := ren.lookup n.sym then
      ws := ws ++ [(n.sym, some h)]
      let (a, p) := Rt.table.getD n.sym (("other", "none"))
      wrs := wrs.push (wrec a p); continue
    if let some d := tcExp[n.sym]? then
      if names.contains (Import.ffiEntryName d) && !hplIds.contains n.sym then
        ws := ws ++ [(n.sym, none)]; wrs := wrs.push (wrec "lean-other" "copy"); continue
    let (a, p) := if tcExp.contains n.sym then ("lean-other", "copy") else Rt.table.getD n.sym ("other", "none")
    rs := rs.push { sym := n.sym, area := a, provider := p, users := n.users, ffi := true }
  let mut so : Std.HashMap String (Array String) := {}
  let mut soOrder : Array String := #[]
  for o in objs do
    for (u, _) in o.undefs do
      unless Rt.cStdout.contains u do continue
      match so[u]? with
      | some us => unless us.contains o.name do so := so.insert u (us.push o.name)
      | none => so := so.insert u #[o.name]; soOrder := soOrder.push u
  for u in soOrder do rs := rs.push { sym := u, area := "io", provider := "none", users := so.getD u #[], ffi := true }
  let idx (a : String) : Nat := Rt.areas.idxOf a
  let srt := fun (a : Array Rt.Rec) => a.qsort fun x y => idx x.area < idx y.area || (idx x.area == idx y.area && x.sym < y.sym)
  return (srt rs, ws, srt wrs)

end Hpl.Driver
