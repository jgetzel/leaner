import Leaner.Annot.Expect
import Hpl.Pass.Unique
import Hpl.Pass.UniqueDeep
import Hpl.Pass.Report

open Hpl

@[expect elab]
def checkOp (o : HplOp) (e : Option Unique.Entry) (rs : List Unique.Own) (mask : List Bool) : Bool :=
  Unique.opEntry? o == e && Unique.opRoles o == some rs && o.mask == mask

def cat (own : Bool) : CatOp := ⟨own, [.slice 0 1 2 false, .get 0 1 3, .elem 3], some 1⟩

#guard checkOp (.cat (cat true)) (some ⟨[.target, .retain, .retain, .retain], .excl, .alloc⟩)
  [.target, .retain, .retain, .retain] [false, true, true, true]
#guard checkOp (.cat (cat false)) (some ⟨List.replicate 4 .retain, .excl, .alloc⟩)
  (List.replicate 4 .retain) (List.replicate 4 true)
#guard checkOp (.cat ⟨true, [], none⟩) (some ⟨[.target], .excl, .alloc⟩) [.target] [false]
#guard checkOp (.cat ⟨false, [], none⟩) (some ⟨[], .excl, .alloc⟩) [] []

#guard checkOp (.drop .excl) none [.retain] [true]
#guard checkOp (.drop .owned) none [.retain] [true]
#guard checkOp (.drop .get) none [.retain, .owned] [true, false]
#guard [false, true].all fun pool =>
  checkOp (.drop (.free pool)) none [.owned, .owned] [false, false] &&
  checkOp (.drop (.moveout ⟨3, 24, [0, 2], 2, false, pool⟩)) none [.owned, .retain, .retain] [false, true, true]

#guard checkOp (.late .note) (some ⟨[.target, .borrow], .iff, .none⟩) [.target, .owned] [false, false]
#guard checkOp (.fuse .faFill) (some ⟨[.borrow], .fresh, .alloc⟩) [.retain, .owned] [true, false]
#guard checkOp (.fuse .strOfArr) (some ⟨[.borrow], .fresh, .alloc⟩) [.borrow] [true]
#guard checkOp (.fuse .stackLow) none [] []
#guard checkOp (.lb .link) (some ⟨[.owned, .owned, .borrow], .fresh, .none⟩) [.owned, .owned, .owned] [false, false, false]
#guard checkOp (.lb .hole) none [] []
#guard checkOp (.excl (.write (.arr .arr .set))) (some ⟨[.target, .borrow, .owned], .iff, .none⟩)
  [.erased, .target, .borrow, .owned, .erased] [false, false, true, false, false]
#guard (Unique.opEntry? (.arr .push .u64)).isNone && (Unique.opRoles (.arr .push .u64)).isNone

def fake : ExtFn := (CatOp.mk false [.elem 0, .elem 1] none).sig.ext (.standard "lean_nat_sub")

#guard (Unique.entry? fake).isNone
#guard Unique.roles fake == [.retain, .retain]
#guard Unique.entry? { fake with kind := .standard "lean_array_push" } == AOp.uniq .arr .push

def transfer (e : Expr) (exts : List ExtFn := []) : Bool × List DiagId := Id.run do
  let d : Decl := { name := `check, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal
                    body := .let 2 (.internal) false e (.ret 2) }
  let p : Program := { decls := [d], exts }
  let some (_, _, s) := (Unique.analyse {} p (Unique.retains p) [] {} {} (({} : Std.HashMap Lean.Name Lean.Name).insert d.name d.name)).head?
    | return (false, [])
  return (s.facts.any fun f => f.var == 2 && f.kind == "unique", s.diags.toList.map (·.id))

#guard transfer (.op (.cat ⟨false, [.elem 0, .elem 1], none⟩) [0, 1]) == (true, [.noAllocAlloc])
#guard transfer (.prim fake.name [0, 1]) [fake] == (false, [.noAllocCall])

def deepResult (e : Expr) (params : List (Var × Place.TL)) (borrowed : List Var := []) (exts : List ExtFn := []) : Bool :=
  let d : Decl := { name := `check, formals := params.map (fun (x, tl) => { x, tl, borrowed := borrowed.contains x }), ret := .internal, body := .let 3 (.internal) false e (.ret 3) }
  let p : Program := { decls := [d], exts }
  let s := Unique.Deep.walkDecl {} p (Unique.Ctx.index p) (Unique.retains p) (fun _ => true) {} {} {} {} d (some fun _ => .deep)
  (Unique.Deep.resultOf d s).isNone

def swapParams : List (Var × Place.TL) := [(0, .internal), (1, .usize), (2, .usize)]

#guard deepResult (.op (.excl .uswap) [0, 1, 2]) swapParams
#guard !deepResult (.op (.excl .uswap) [0, 1, 2]) swapParams [0]
#guard !deepResult (.op (.excl (.write .uswap)) [0, 1, 2]) swapParams
#guard deepResult (.prim ExclOp.uswap.name [0, 1, 2]) swapParams [] [ExclOp.uswap.ext]
#guard deepResult (.prim fake.name [0, 1]) [(0, .internal), (1, .internal)] [] [fake]
#guard !deepResult (.op (.cat ⟨false, [.elem 0, .elem 1], none⟩) [0, 1]) [(0, .internal), (1, .internal)]

#guard [HplOp.cat (cat true), .arr .push .u64, .drop .get, .excl .test, .lb .hole].all (·.standard?.isNone)
#guard (HplOp.excl .uswap).standard? == some "lean_array_uswap"
#guard (HplOp.late .note).standard? == some LateOp.note.sym
#guard (HplOp.fuse .faFill).standard? == some FuseOp.faFill.sym

def reportOp (o : HplOp) (xs : List Operand) (uniq : List Var := []) : List String × Option Var :=
  let body := Code.let 5 .internal false (.op o xs) (.ret 5)
  let writes := uniq.foldl (fun w y => w.add 5 (.op o xs) y .inferred) ({} : Decl.Writes)
  let d : Decl := { name := `probe, formals := [], ret := .internal, body, writes }
  let p : Program := { decls := [d] }
  let P := Report.Prog.of p
  ((Report.nodeKinds (Report.Cx.of P d) {} body).map (·.1), Report.uniqTarget P body)

#guard reportOp (.excl .uswap) [1, 2, 3] == (["uniq", "bounds"], some 1)
#guard reportOp (.excl .uswap) [1, 2, 3] [1] == (["bounds"], some 1)
#guard reportOp (.excl (.write (.arr .arr .set))) [0, 1, 2, 3, 4] == ([], some 1)
#guard reportOp (.excl (.write (.arr .arr .set))) [0] == ([], none)
#guard reportOp (.cat (cat false)) [0, 1, 2, 3] == (["alloc"], some 0)
#guard reportOp (.cat (cat true)) [0, 1, 2, 3] == (["uniq"], some 0)
