import Leaner.Annot.Expect
import Hpl.Front.Codec
import Hpl.Front.Fresh
import Hpl.Pass.Unbox.Conv
import Hpl.Driver.RepReport
open Gear

open Hpl

namespace ConversionIr

@[expect elab]
def arrayKey : Ty.Lean := .app ``Array [0] [.u8Ty]

def arr := Place.TL.stated arrayKey (.arr .u8)
def boxed := Place.TL.stated arrayKey .obj
def fixed := Place.TL.stated (.sized 2 arrayKey) (.fixed 2 .u8)

def converted (u v : Place.TL) : Option Decl := do
  let ctx : Unbox.Ctx := { decl := `convert, sigs := {}, workers := {}, exts := {}, ret := v.lay, word := 64 }
  let s : Unbox.St := { next := 1, tys := ({} : Std.HashMap Var Ty).insert 0 u.lay,
                         keys := ({} : Std.HashMap Var Ty.Lean).insert 0 u.key }
  let (r, s) ← ((Unbox.asTy 0 v.lay .ret v.key ctx).run s).toOption
  return { name := `convert, formals := [{ x := 0, tl := u }], ret := v, body := Code.wrapPlainArr s.pre (.ret (.of r)) }

def plans (u v : Place.TL) : List Conversion :=
  (converted u v).toList.flatMap fun d => (Rep.events (.of { decls := [d] }) d).map (·.plan)

#guard plans arr fixed == [⟨⟨arr.key, arr.lay⟩, ⟨fixed.key, fixed.lay⟩, .ret, .toFixed, none⟩]
#guard plans fixed arr == [⟨⟨fixed.key, fixed.lay⟩, ⟨arr.key, arr.lay⟩, .ret, .ofFixed, none⟩]
#guard plans arr boxed == [.coerce arrayKey arr.lay .obj .ret none]
#guard plans boxed arr == [.coerce arrayKey .obj arr.lay .ret none]
#guard (plans arr fixed).all fun c => Codec.decode (Codec.encode c) == some c

def param (erased := false) : ExtParam := { ty := .obj, erased, borrow := false }

def ext : ExtFn := { name := `ext, kind := .lean "ext", params := [param, param], ret := .obj }

def ffi : ExtFn :=
  { ext with kind := .cffi "ffi" "" [.val "a" .u64 false, .val "b" .f64 false] .unit, params := [param true, param, param true, param] }

#guard (Boundary.extArgSite ffi 0).isNone
#guard Boundary.extArgSite ffi 1 matches some (.cffiArg (some (.val "a" .u64 false)))
#guard Boundary.extArgSite ffi 3 matches some (.cffiArg (some (.val "b" .f64 false)))
#guard (Boundary.extArgSite ffi 4).isNone

def localFn : Decl := { name := `privateFn, formals := [{ x := 0, tl := boxed }], ret := boxed, body := .ret 0 }

def cb : Decl :=
  { name := `cb, formals := [{ x := 0, tl := arr }], ret := boxed, body :=
        .let 1 boxed false (.box arr.lay 0) <|
        .let 2 boxed false (.prim `ext [1, 1]) <|
        .let 3 boxed false (.call `privateFn [1]) <|
        .let 4 boxed false (.pap `privateFn "" 1 [1]) <|
        .let 5 boxed false (.pap `stock "" 1 [1]) <|
        .let 6 boxed false (.ap 5 [1]) <|
        .ret 1 }

def sample : Program := { decls := [cb, localFn], exts := [ext], callbacks := [{ fn := `cb, sym := "", state := none, args := [], ret := .unit, rty := .obj, lps := [], lret := .obj }] }

def stamped : Program := Rep.stampProgram sample
def stampedCb := stamped.decls.head!
def sites := (Rep.events (.of stamped) stampedCb).flatMap (·.sites)

#guard (Rep.events (.of sample) cb).all (·.sites.isEmpty)
#guard sites.map RepReport.siteText == ["externParam", "externParam", "papArg", "apply", "callback"]
#guard ((RepReport.conversionRows "test" stamped).filter (·.kind == "walkAtSite")).length == 5
#guard ((RepReport.conversionRows "test" sample).filter (·.kind == "walkOffSite")).length == 1

def recorded (ctx : Unbox.Ctx) (u v : Place.TL) (edge : Conversion.Edge) (defs : List (Var × Expr) := []) : List (Option Boundary.Site) :=
  let ctx := { ctx with decl := `convert, ret := v.lay }
  let s : Unbox.St := { next := 1, tys := ({} : Std.HashMap Var Ty).insert 0 u.lay,
                         keys := ({} : Std.HashMap Var Ty.Lean).insert 0 u.key,
                         defs := defs.foldl (fun m (x, e) => m.insert x e) {} }
  match (Unbox.asTy 0 v.lay edge v.key ctx).run s with
  | .ok (_, s) => s.pre.toList.map fun (_, t, e) => match e with
    | .conv c y => (c.plan (s.keys.getD y.var .anyTy) t.key).bind (·.site)
    | _ => catchall% none
  | .error _ => []

def siteCtx : Unbox.Ctx :=
  { decl := `convert, sigs := ({} : Std.HashMap Lean.Name (List Ty × Ty)).insert `privateFn ([.obj], .obj), workers := {}, ret := .obj, word := 64,
    exts := ({} : Std.HashMap Lean.Name ExtFn).insert `ext ext,
    sites := { visible := fun f => f == `convert || f == `privateFn }, self := `convert }

#guard recorded siteCtx arr boxed (.arg `ext 0) == [some (.externParam .obj false false)]
#guard recorded siteCtx arr boxed (.arg `privateFn 0) == [some .leanParam]
#guard recorded siteCtx arr boxed (.arg `absent 0) == [none]
#guard recorded siteCtx arr boxed (.applyArg 0) == [some .apArg]
#guard recorded siteCtx arr boxed .ret == [some .leanResult]
#guard recorded siteCtx arr boxed .localValue == [none]
#guard recorded { siteCtx with self := `worker } arr boxed .ret == [none]
#guard recorded siteCtx boxed arr .localValue [(0, .ap 5 [1])] == [some .apArg]
#guard recorded siteCtx boxed arr .localValue [(0, .prim `ext [])] == [some (.externResult false)]
#guard recorded siteCtx boxed arr .localValue [(0, .call `privateFn [])] == [some .leanResult]
#guard recorded { siteCtx with sites := { siteCtx.sites with callbacks := ({} : Std.HashSet Lean.Name).insert `privateFn } } arr boxed (.arg `privateFn 0) == [some .callback]

def readSite (a : Expr) (exts : List ExtFn := []) : List String :=
  let d := { localFn with name := `reader, formals := [], body := Code.let 0 boxed false a (.let 1 arr false (.unbox arr.lay 0) (.ret 1)) }
  let p : Program := { decls := [d, localFn], exts }
  let p := Rep.stampProgram p
  (Rep.events (.of p) p.decls.head!).flatMap fun c => c.sites.map RepReport.siteText

#guard readSite (.call `privateFn []) == []
#guard readSite (.prim `ext []) [{ ext with params := [] }] == ["externResult"]
#guard readSite (.prim `ext []) [{ ext with params := [], kind := .static "x" .u8 #[] }] == ["constRead"]
#guard readSite (.prim `ext []) [{ ext with params := [], kind := .hpl "x" [] .obj }] == []

def generic := Place.TL.stated .anyTy .obj

def passThrough : Decl :=
  { name := `passThrough, formals := [{ x := 0, tl := generic }, { x := 1, tl := boxed }], ret := generic, body := .ret 0 }

def forwarding (v : Operand) : Decl :=
  { name := `caller, formals := [{ x := 0, tl := arr }], ret := arr, body :=
      .let 1 boxed false (.box arr.lay 0) <|
      .let 2 boxed false (.call `passThrough [v, 1]) <|
      .let 3 arr false (.unbox arr.lay 2) (.ret 3) }

def directSites (d : Decl) (c := forwarding 1) : List String :=
  let p := Rep.stampProgram { decls := [c, d] }
  (Rep.events (.of p) p.decls.head!).flatMap fun event => event.sites.map RepReport.siteText

#guard Boundary.Site.erased.lay .u64 == .obj
#guard Boundary.Site.erased.lay arr.lay == arr.lay
#guard directSites passThrough == ["erased", "erased"]
#guard directSites { passThrough with formals := [{ x := 0, tl := boxed }, { x := 1, tl := generic }], ret := boxed } == ["erased"]
#guard directSites passThrough (forwarding { var := 1, cast := some .any }) == ["erased"]
#guard directSites { passThrough with name := `absent } == []
#guard directSites { passThrough with formals := [{ x := 0, tl := .erased }, { x := 1, tl := .stated (.var 0) .obj }], ret := .erased } == []
#guard directSites { passThrough with formals := [{ x := 0, tl := generic.relay arr.lay }, { x := 1, tl := generic.setWant arr.lay }], ret := generic.relay arr.lay } == []
#guard directSites { passThrough with made := [(`entry, .clo 1)] } == ["erased", "closureEntry", "erased"]
#guard ([generic, arr, .erased, .internal, .internal, .stated (.var 0) .obj,
        .stated (.const ``lcVoid) .obj, .stated .lbFrameTy .obj] : List Place.TL).all fun actual =>
  let e := Rep.Env.of { decls := [passThrough] }
  (e.argSite passThrough.name 0 actual).isNone && (e.resultSite passThrough.name actual).isNone
#guard [Ty.Lean.listOf .anyTy, .listOf .erasedTy, .app ``Array [] [.app ``Prod [] [.natTy, .anyTy]]].all fun key =>
  let e := Rep.Env.of { decls := [passThrough] }
  let actual := Place.TL.stated key .obj
  e.argSite passThrough.name 0 actual == some .erased && e.resultSite passThrough.name actual == some .erased
#guard (RepReport.conversionRows "test" (Rep.stampProgram { decls := [forwarding 1, passThrough] })).map (·.kind) == ["walkAtSite", "walkAtSite"]
#guard (RepReport.conversionRows "test" { decls := [forwarding 1, passThrough] }).map (·.kind) == ["walkOffSite", "walkOffSite"]

def moved : Program :=
  { decls := (Rep.stampProgram { decls := [forwarding 1, passThrough] }).decls.take 1 ++ [{ passThrough with formals := [{ x := 0, tl := boxed }, { x := 1, tl := boxed }], ret := boxed }] }
#guard (RepReport.conversionRows "test" (Rep.stampProgram { decls := [forwarding 1, passThrough] })).map (·.stale) == ["live", "live"]
#guard (RepReport.conversionRows "test" moved).map (·.stale) == ["stale", "stale"]
#guard (RepReport.staleRow "test" (RepReport.conversionRows "test" moved)).cause == "stage=test;n=2"

def sumTL := Place.TL.stated (.const `S) (.sum (.lean (.const `S)))
def sumTL' := Place.TL.stated (.const `S) .obj
def sumNode (edge : Conversion.Edge) : Conv := { src := sumTL.lay, dst := sumTL'.lay, edge := some edge }
def dispatch : Decl := { name := `dispatch, formals := [{ x := 0, tl := sumTL }], ret := sumTL', body := .let 1 sumTL' false (.conv (sumNode (.arg `helper 0)) 0) (.ret 1) }

def helper : Decl :=
  { name := `helper, formals := [{ x := 0, tl := sumTL }], ret := sumTL, body :=
        .let 1 sumTL false (.call `inner [0]) (.ret 1) }

def inner : Decl :=
  { name := `inner, formals := [{ x := 0, tl := sumTL }], ret := sumTL, body :=
        .let 1 boxed false (.vfield 0 0 0) <|
        .let 2 arr false (.unbox arr.lay 1) <|
        .let 3 sumTL false (.vmk 0 [2]) (.ret 3) }

#guard (Rep.events (.of { decls := [inner] }) inner).all (·.origin.any (·.read == some (.sum 0 0)))

def renamed := Fresh.renAll (fun f => .str f "copy") { decls := [dispatch, helper, inner] }
#guard (renamed.decls.flatMap (Rep.events (.of renamed))).any (·.plan.edge == .arg `helper.copy 0)
#guard !(renamed.decls.flatMap (Rep.events (.of renamed))).any (·.plan.edge == .arg `helper 0)

def ordinary : Decl :=
  { name := `ordinary, formals := [{ x := 0, tl := fixed }], ret := fixed, body :=
        .let 1 .u8 false (.field 0 0) <|
        .let 2 .u8 false (.field 1 0) <|
        .let 3 fixed false (.mk [1, 2]) (.ret 3) }

#guard (Rep.events (.of { decls := [ordinary] }) ordinary).isEmpty

def reused : Decl :=
  { name := `reused, formals := [{ x := 0, tl := .u64 }, { x := 1, tl := .internal }], ret := .internal, body :=
        .let 2 (.stated .u64Ty .obj) false (.boxReuse .u64 0 1) (.ret 2) }
#guard (Rep.events (.of { decls := [reused] }) reused).map (·.plan.op) == [.boxReuse]

def reshapeCost (src dst : Ty) : Rep.Cost :=
  Rep.cost (.of { decls := [] }) { src, dst }
def pairOf (t : Ty) := Ty.struct (.lean (.const `Pair)) (Layout.fixedRec [(.obj 0, t), (.obj 1, t)])
#guard reshapeCost (pairOf .obj) (pairOf .obj) == .bounded
#guard reshapeCost (pairOf (.arr .u64)) (pairOf (.arr .obj)) == .walk
#guard reshapeCost (.arr .u64) (.arr .obj) == .walk
#guard reshapeCost (pairOf .obj) .obj == .bounded

def pairArray (k : Ty.Lean) (params := [0, 1]) (i := 0) (j := 1) : Place.TL :=
  let e := Ty.Lean.app ``Prod [] [k, .natTy]
  .stated (.app ``Array [0] [e]) (.arr (.struct (.lean e) (Layout.structRec 0 [(.obj i, .obj), (.obj j, .obj)] none params)))

def genericPairs := pairArray .anyTy
def stringPairs := pairArray (.const ``String)

#guard plans genericPairs stringPairs == [⟨⟨genericPairs.key, genericPairs.lay⟩, ⟨stringPairs.key, stringPairs.lay⟩, .ret, .retag, none⟩]
#guard reshapeCost stringPairs.lay genericPairs.lay == .bounded
#guard !genericPairs.lay.sameArrayStorage (pairArray .natTy [1]).lay
#guard !genericPairs.lay.sameArrayStorage (pairArray .natTy [0, 1] 1 0).lay
#guard !stringPairs.lay.sameArrayStorage (pairArray .natTy).lay
#guard !(Ty.arr (pairOf .u64)).sameArrayStorage (.arr (pairOf .u64))
#guard (Conv.layKind { src := .arr .u64, dst := .arr .obj, slot := true }) == .reshape

def spinBody (i m : Nat) : Code :=
  (List.range m).foldr (fun j b => .let (j + 1) arr false (.call (.num `caller j) [0]) b)
    (.let (m + 1) arr false (.call (.num `spin i) [0]) (.ret (.of (m + 1))))

def loopNest (k m : Nat) : Program :=
  let callers := (List.range m).map fun j => { (forwarding 1) with name := .num `caller j }
  let spins := (List.range k).map fun i => ({ name := .num `spin i, formals := [{ x := 0, tl := arr }], ret := arr, body := spinBody i m } : Decl)
  { decls := spins ++ callers ++ [passThrough] }

def nestRows := RepReport.conversionRows "test" (Rep.stampProgram (loopNest 12 12))
#guard nestRows.length == 4 * 12 + 12 + 12
#guard (nestRows.filter (·.kind == "loopCount")).length == 2 * 12
#guard (nestRows.filter (·.kind == "loopCount")).all (·.cause.endsWith ";n=12")
#guard (nestRows.filter (·.kind == "loopSet")).length == 12 + 12

end ConversionIr
