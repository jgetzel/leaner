import Leaner.Annot.Expect
import Leaner.Annot.CLayout
import Hpl.Front.Layout.Table
import Hpl.Driver.RepReport
import Hpl.Back.EmitC.CType
import Hpl.Back.EmitC.Prelude

open Hpl

namespace LayoutOfOrder

def orderText : Order → String
  | .lean => "lean"
  | .hpl => "hpl"
  | .c none => "c"
  | .c (some _) => "c_layout"

partial def tyText : Ty → String
  | .struct k r => s!"struct({k.render};{orderText r.order}{if r.planar then ";planar" else ""};{",".intercalate (r.fields.map fun f => tyText f.2)})"
  | .arr e => s!"arr({tyText e})"
  | .adt k => s!"cell({k.render})"
  | .sum k => s!"sum({k.render})"
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.u128) => t.show

def layText : Except String (Option Ty) → String
  | .ok none => "lean"
  | .ok (some t) => tyText t
  | .error e => s!"error({e.replace "\t" " " |>.replace "\n" " "})"

def same (a : Except String (Option Ty)) (aa : RepReport.Adts) (b : Except String (Option Ty)) (ba : RepReport.Adts) : Bool :=
  match a, b with
  | .ok none, .ok none => true
  | .ok (some x), .ok (some y) => Ty.sameStorage x y && (RepReport.recordIssue? aa ba x).isNone && (RepReport.recordIssue? ba aa y).isNone
  | .ok _, .ok _ | .ok _, .error _ | .error _, _ => false

structure P where
  x : Float
  y : UInt32

structure Mix where
  a : UInt8
  s : String
  b : UInt64
  c : UInt16
  n : USize
  f : Float32

structure Nest where
  t : UInt8
  p : P
  q : UInt16

@[c_layout] structure CL where
  a : UInt8
  b : UInt64
  c : UInt16

structure S3 where
  a : String
  b : String
  c : String

inductive T where
  | leaf
  | node (l : T) (v : UInt64) (r : T)

mutual
inductive Branch where
  | mk (next : Twig) (ids : Array UInt64) (nested : Option (Branch × UInt32))
inductive Twig where
  | leaf (bytes : Array UInt8)
  | node (branches : Array Branch)
end

inductive Sum3 where
  | a (x : UInt64)
  | b (y : Float) (z : UInt8)
  | c

@[expect elab]
def k (n : Lean.Name) : Ty.Lean := .const n

def keys : List Ty.Lean :=
  [k ``P, k ``Mix, k ``Nest, k ``CL, k ``S3, k ``T, k ``Branch, k ``Twig, k ``Sum3,
   .app ``Array [] [k ``P], .app ``Array [] [k ``S3], .app ``Array [] [k ``Branch], .app ``List [] [k ``P],
   .app ``Prod [] [.const ``UInt8, k ``P], .app ``Option [] [k ``Mix], .sized 4 (.app ``Array [] [.const ``UInt32]),
   .bounded (.bits 32) (.const ``Nat), .bounded .word (.const ``Nat)]

def orders : List (List Ty.Lean) :=
  (List.range keys.length).map (fun i => keys.drop i ++ keys.take i) ++ [keys.reverse] ++ keys.map ([·]) ++
    [(keys.drop 9).reverse ++ keys.take 9]

#eval show Lean.CoreM Unit from do
  let pol := ({ flags := Hpl.Options.LayoutPolicy.ofOptions {} } : Layout.Policy)
  for tgt in Target.all do
    let (base, bt) ← Layout.Table.ofKeys tgt.layout pol keys
    for ks in orders do
      let (rs, tab) ← Layout.Table.ofKeys tgt.layout pol ks
      for (key, r) in ks.zip rs do
        let some b := (keys.zip base).lookup key | throwError "missing {key.render}"
        unless same b bt.adts r tab.adts do
          throwError "{tgt.name}: the layout of {key.render} depends on the query order: {layText b} vs {layText r}"

#eval show Lean.CoreM Unit from do
  let pol := ({ flags := Hpl.Options.LayoutPolicy.ofOptions {} } : Layout.Policy)
  let host := Target.host.layout
  let (rs, tab) ← Layout.Table.ofKeys host pol [k ``CL, k ``P, k ``Mix]
  let [.ok (some cl@(.struct _ clr)), .ok (some p@(.struct _ pr)), .ok (some mix)] := rs | throwError "CL, P or Mix is not by value"
  unless clr.order matches .c (some _) do throwError "@[c_layout] CL lost its declared order"
  unless pr.order == .hpl do throwError "P is not in hpl order"
  let some (_, _, clp) := cl.placedOn? host tab.adts | throwError "no placement for CL"
  unless clp.offsets == [0, 8, 16] && clp.size == 24 && clp.align == 8 do throwError "CL offsets {clp.offsets} size {clp.size}"
  let some (_, _, pp) := p.placedOn? host tab.adts | throwError "no placement for P"
  unless pp.offsets == [0, 8] && pp.size == 16 do throwError "P offsets {pp.offsets}"
  let some (_, _, mp) := mix.placedOn? host tab.adts | throwError "no placement for Mix"
  unless mp.offsets == [30, 0, 16, 28, 8, 24] && mp.size == 32 do throwError "Mix offsets {mp.offsets} size {mp.size}"
  let (dr, dt) ← Layout.Table.ofKeys host { pol with order := .declared } [k ``CL]
  unless same rs[0]! tab.adts dr[0]! dt.adts do throwError "CL depends on the record order policy"

def hsum : AdtInfo :=
  { name := .lean (.const `HSum), deep := false, byValue := true,
    ctors := [Layout.leanRec 0 [(.obj 0, .u8)], Layout.leanRec 1 [(.obj 0, .u128), (.obj 1, .u32)], Layout.leanRec 2 [],
      Layout.leanRec 3 [(.obj 0, .f64), (.obj 1, .usize), (.obj 2, .obj)]] }

def wideFields : List (Slot × Ty) := [(.obj 0, .u8), (.obj 1, .u128), (.obj 2, .sum hsum.name), (.obj 3, .u16), (.obj 4, .obj)]

def manual : List Ty :=
  [.sum hsum.name, .struct (.lean (.const `HRec)) (Layout.structRec 0 wideFields), .struct (.lean (.const `HCell)) (Layout.hplRec 0 wideFields)]

structure Out where
  defs : Array String := #[]
  seen : Std.HashSet String := {}
  records : Nat := 0
  sums : Nat := 0
  wide : Nat := 0

partial def emitC (d : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (o : Out) (t : Ty) : Except String Out := do
  let n := EmitC.tyName t
  if o.seen.contains n then return o
  let o := { o with seen := o.seen.insert n }
  let size (sa : Nat × Nat) : List String :=
    [s!"_Static_assert(sizeof({n}) == {sa.1}, \"{n} size\");", s!"_Static_assert(_Alignof({n}) == {sa.2}, \"{n} align\");"]
  match t with
  | .struct _ r =>
    let some c := EmitC.Conv.of d adts {} t | throw s!"no C conversion for {repr t}"
    let .record _ _ order := c.shape | return o
    let o ← r.fields.foldlM (fun o f => emitC d adts o f.2) o
    let some (_, _, p) := t.placedOn? d adts | throw s!"no placement for {repr t}"
    let cdef ← match t.cAbi? with
      | some a => do pure ((← EmitC.cStructDef d t a).map C.Top.print)
      | none => pure []
    let offs := p.offsets.zipIdx.map fun (off, i) => s!"_Static_assert(__builtin_offsetof({n}, {EmitC.Gen.member t i}) == {off}, \"{n} {EmitC.Gen.member t i}\");"
    let wide := if r.fields.any (·.2 matches .u128) then 1 else 0
    return { o with defs := o.defs ++ cdef.toArray ++ #[(EmitC.Conv.recordTypedef t r order).print] ++ (size (p.size, p.align) ++ offs).toArray,
                    records := o.records + 1, wide := o.wide + wide }
  | .sum k =>
    let some a := adts[k]? | throw s!"no constructors for {k.render}"
    let o ← a.vals.foldlM (fun o fs => fs.foldlM (emitC d adts) o) o
    let some sa := t.layoutOn? d adts | throw s!"no layout for {k.render}"
    return { o with defs := o.defs.push (EmitC.Conv.sumTypedef t a).print ++ (size sa).toArray, sums := o.sums + 1 }
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .arr _ | .adt _ | .u128 => return o

#eval show Lean.CoreM Unit from do
  let pol := ({ flags := Hpl.Options.LayoutPolicy.ofOptions {} } : Layout.Policy)
  let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
  let clang := System.FilePath.mk ((out.stdout.splitOn "\n").headD "") / "bin" / "clang"
  for tgt in Target.all do
    let d := tgt.layout
    for order in [Layout.RecordOrder.hpl, .declared] do
      let (rs, tab) ← Layout.Table.ofKeys d { pol with order } (keys ++ [.app ``Prod [] [.const ``UInt8, .const ``UInt64], .app ``Prod [] [k ``P, .const ``USize]])
      let adts := tab.adts.insert hsum.name hsum
      let tys := rs.filterMap (fun | .ok (some t) => some t | _ => none) ++ manual
      let o ← match tys.foldlM (emitC d adts) {} with
        | .ok o => pure o
        | .error e => throwError "{tgt.name}: {e}"
      if o.records < 6 || o.sums < 2 || o.wide < 2 then throwError "{tgt.name}: only {o.records} records, {o.sums} sums, {o.wide} with UInt128"
      let (w, a) := Ty.u128On d
      let head := ["typedef __UINT8_TYPE__ uint8_t;", "typedef __UINT16_TYPE__ uint16_t;", "typedef __UINT32_TYPE__ uint32_t;",
        "typedef __UINT64_TYPE__ uint64_t;", "typedef __INT8_TYPE__ int8_t;", "typedef __INT16_TYPE__ int16_t;", "typedef __INT32_TYPE__ int32_t;",
        "typedef __INT64_TYPE__ int64_t;", "typedef __SIZE_TYPE__ size_t;", "#define offsetof(t, m) __builtin_offsetof(t, m)",
        "typedef struct lean_object lean_object;", EmitC.u128Types.print,
        s!"_Static_assert(sizeof(hpl_u128) == {w}, \"hpl_u128 size\");", s!"_Static_assert(_Alignof(hpl_u128) == {a}, \"hpl_u128 align\");"]
      let (h, path) ← IO.FS.createTempFile
      h.putStr ("\n".intercalate (head ++ o.defs.toList) ++ "\n")
      h.flush
      let r ← IO.Process.output { cmd := clang.toString, args := #["-target", tgt.triple, "-ffreestanding", "-fsyntax-only", "-x", "c", path.toString] }
      IO.FS.removeFile path
      unless r.exitCode == 0 do throwError "{tgt.name}: clang disagrees with hpl's layout of the C it emits:\n{r.stderr}"

end LayoutOfOrder
