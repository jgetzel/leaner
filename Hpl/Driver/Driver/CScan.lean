module

import Hpl.Back.Startup
import Gear.CText
import Hpl.Front.IrFold
public import Hpl.Back.Rt
public import Hpl.Back.Live
public import Hpl.Front.Closed
public import Lean.CoreM
import Hpl.Back.EmitC.Names
import Hpl.Base.RuntimeNames
import Hpl.Front.Import.Rt
import Hpl.Driver.Driver.Source
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.LCNF.PhaseExt

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

def globalDefinitions (defs : Array Live.Def) : Std.HashSet String :=
  defs.foldl (fun s d => if !d.stat then s.insert d.name else s) {}

def exportNames : CoreM (Std.HashMap String Name × Std.HashSet String) := do
  let env ← getEnv
  let mut prog : Std.HashSet String := {}
  let mut tc : Std.HashMap String Name := {}
  for i in [0:env.header.moduleNames.size] do
    let isTc := Startup.toolchain env.header.moduleNames[i]!
    for (d, e) in exportAttr.ext.getModuleEntries env i do
      if isTc then tc := tc.insert e.toString d else prog := prog.insert e.toString
  prog := (exportAttr.ext.getState env).2.foldl (fun s _ e => s.insert e.toString) prog
  return (tc, prog)

private def irCNames (acc : Array String) : IR.FnBody → Array String :=
  FnBody.fold (fun acc b => match b with
    | .vdecl _ ty e _ => acc ++ exprNames ty e
    | .set .. => acc.push "lean_ctor_set"
    | .setTag .. => acc.push "lean_ctor_set_tag"
    | .uset .. => acc.push "lean_ctor_set_usize"
    | .sset _ _ _ _ ty _ => acc ++ ((scalar ty).map (s!"lean_ctor_set_{·}")).toArray
    | .inc _ n c _ _ => acc.push (if c then (if n == 1 then "lean_inc" else "lean_inc_n") else if n == 1 then "lean_inc_ref" else "lean_inc_ref_n")
    | .dec _ _ c _ _ => acc.push (if c then "lean_dec" else "lean_dec_ref")
    | .del .. => acc.push "lean_del_object"
    | .case .. => acc.push "lean_obj_tag"
    | .unreachable => acc.push "lean_internal_panic_unreachable"
    | .jdecl .. | .ret _ | .jmp .. => acc) acc
where
  scalar : IR.IRType → Option String
    | .uint8 => some "uint8" | .uint16 => some "uint16" | .uint32 => some "uint32" | .uint64 => some "uint64"
    | .usize => some "usize" | .float => some "float" | .float32 => some "float32" | _ => none
  exprNames (ty : IR.IRType) : IR.Expr → Array String
    | .ctor i _ => if i.isRef then #["lean_alloc_ctor", "lean_ctor_set"] else #["lean_box"]
    | .reset .. => #["lean_is_exclusive", "lean_ctor_release", "lean_dec_ref", "lean_box"]
    | .reuse .. => #["lean_alloc_ctor", "lean_ctor_set_tag", "lean_ctor_set"]
    | .proj .. => #["lean_ctor_get"]
    | .uproj .. => #["lean_ctor_get_usize"]
    | .sproj .. => ((scalar ty).map (s!"lean_ctor_get_{·}")).toArray
    | .fap .. => #[]
    | .pap .. => #["lean_alloc_closure", "lean_closure_set"]
    | .ap _ ys => #[(Rt.ApplyEntry.forArity ys.size).leanSym]
    | .box xty _ => #[((scalar xty).filter (· ∉ ["uint8", "uint16"])).elim "lean_box" (s!"lean_box_{·}")]
    | .unbox _ => #[((scalar ty).filter (· ∉ ["uint8", "uint16"])).elim "lean_unbox" (s!"lean_unbox_{·}")]
    | .lit (.str _) => #["lean_mk_string_unchecked"]
    | .lit (.num v) => if !ty.isObj then #[] else if v < UInt32.size then #["lean_unsigned_to_nat"] else #["lean_cstr_to_nat"]
    | .isShared _ => #["lean_is_exclusive"]

private def leanCodeSyms (exports : Std.HashMap String Name) (root : Name) : CoreM (Array String) := do
  let env ← getEnv
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut out : Std.HashSet String := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match IR.findEnvDecl env n with
    | some (.fdecl (body := b) ..) =>
      out := (irCNames #[] b).foldl (·.insert ·) out
      todo := todo ++ Import.irRefs b
    | some (.extern _ _ _ ext) =>
      match getExternEntryFor ext `c with
      | some (.standard _ s) =>
        match exports[s]? with
        | some d => todo := todo.push d
        | none => out := out.insert s
      | some (.inline _ p) => out := (Startup.patternNames p).foldl (·.insert ·) out
      | some (.adhoc _) | some .opaque | none => pure ()
    | none => pure ()
  return out.toArray

def rtRecords (ds : Array Live.Def) (names : Array Name) (openRs : Array Closed.Rec) (renames : List (String × String) := []) :
    CoreM (Array Rt.Rec × Std.HashMap String Name) := do
  let env ← getEnv
  let lcl ← getLocalImpureDecls
  let locals : NameSet := lcl.foldl (·.insert ·) {}
  let defined : NameSet := names.foldl (·.insert ·) {}
  let mut fns : Std.HashMap String Name := {}
  for n in names ++ lcl do
    if let .ok s := EmitC.symbolIn env locals defined n then unless fns.contains s do fns := fns.insert s n
  let defd : Std.HashSet String := ds.foldl (·.insert ·.name) {}
  let (exports, _) ← exportNames
  let calls : Std.HashMap String Name := openRs.foldl (init := {}) fun m r =>
    match r.kind, r.fields.lookup "how", r.fields.lookup "sym", r.fields.lookup "callee" with
    | "call", some "call", some s, some g => m.insert s g.toName
    | _, _, _, _ => m
  let mut lean : Std.HashMap String (Array String) := {}
  for d in ds do
    for r in d.refs do
      if defd.contains r || Rt.table.contains r || lean.contains r then continue
      if let some n := exports[r]? <|> calls[r]? then lean := lean.insert r (← leanCodeSyms exports n)
  let fns' := fns
  let lean' := lean
  let ren : Std.HashMap String String := renames.foldl (fun m (l, h) => m.insert l h) {}
  let originals : Std.HashMap String String := renames.foldl (fun m (l, h) => m.insert h l) {}
  let provider (s : String) := Rt.table[s]? <|> originals[s]?.bind (Rt.table[·]?)
  return (Rt.records ds (fun s => fns'.contains (rtBase s)) (lean'.getD · #[]) (ren[·]?) provider, fns)
where
  rtBase (s : String) : String :=
    let s := ((s.dropPrefix? "_init_").map (·.toString)).getD s
    ((s.dropSuffix? "___boxed").map (·.toString)).getD s

def renderRt (file : String) (json : Bool) (modName : Name) (fns : Std.HashMap String Name) (r : Rt.Rec) : CoreM String := do
  let fn? := if r.ffi then none else r.users.findSome? fun u => fns[rtRecords.rtBase u]?
  let pos ← match fn? with
    | some f => position file f
    | none => pure s!"{file}:1"
  let fn := if r.ffi then r.users[0]?.getD modName.toString else (fn?.map toString).getD modName.toString
  if json then
    let fields : List (String × Json) := [("record", "rt"), ("pos", pos), ("fn", fn), ("sym", r.sym), ("area", r.area), ("provider", r.provider),
      ("users", Json.num r.users.size)]
    return (Json.mkObj (fields ++ (r.via.map fun v => [("via", Json.str v)]).getD [])).compress
  return s!"{pos} rt {fn} sym={r.sym} area={r.area} provider={r.provider} users={r.users.size}{(r.via.map (s!" via={·}")).getD ""}"

end Hpl.Driver
