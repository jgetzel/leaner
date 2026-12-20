import Leaner.Annot.Expect
import Hpl.Pass.Fold
import Hpl.Pass.RC
import Hpl.Driver.RepReport

open Hpl

namespace FoldConversionIr

@[expect elab]
def candidate (n : Lean.Name) (k : Ty.Lean) (edge : Conversion.Edge := .ret) (src : Ty := .u64) : Decl :=
  let out := Place.TL.stated k .obj
  { name := n, made := [(`base, .fast)], formals := [{ x := 0, tl := .stated k .u64 }], ret := out, body :=
    .let 1 out false (.conv (.ofPlan { Conversion.coerce k .u64 .obj edge none with src.lay := src }) 0) (.ret 1) }

def folded (ds : List Decl) := Fold.merge { decls := ds } (fun _ => false)

def merged (k : Ty.Lean) := folded [candidate `a .u64Ty, candidate `b k]

def plans (p : Program) := (p.decls.flatMap (Rep.events (.of p))).map (·.plan)

#guard (merged .u64Ty).1.decls.map (·.ret.key) == [.u64Ty]
#guard (merged .u64Ty).2.size == 1
#guard (RepReport.conversionRows "test" (merged .u64Ty).1).map (·.kind) == ["convSite"]
#guard (merged .u64Ty).1.decls.all fun d => (Rep.events (.of (merged .u64Ty).1) d).map (·.plan.edge) == [.ret]

def signed := Ty.Lean.const ``Int64
def conflicting := merged signed
#guard conflicting.2.isEmpty
#guard conflicting.1.decls.map (·.ret.key) == [.u64Ty, signed]
#guard plans conflicting.1 == [.coerce .u64Ty .u64 .obj .ret none, .coerce signed .u64 .obj .ret none]
#guard (RepReport.conversionRows "test" conflicting.1).map (·.kind) == ["convSite", "convSite"]
#guard (RepReport.detailRows {} "final" true conflicting.1).all (!·.cause.contains "class=unknown")


def requested (n : Lean.Name) (edge : Conversion.Edge) : Decl := candidate n .u64Ty edge

def edges := folded [requested `a .ret, requested `b .localValue, requested `c .ret]
#guard edges.1.decls.map (·.name) == [`a, `b]
#guard (plans edges.1).map (·.edge) == [.ret, .localValue]
#guard !Fold.sameKey (requested `a .ret) (requested `a .localValue)

def storage (r : Rec) : Decl := candidate `a .u64Ty .ret (.arr (.struct (.lean .natTy) r))
def flat := Layout.structRec 0 [(.obj 0, .obj)]
#guard Fold.sameKey (storage flat) (storage flat)
#guard !Fold.sameKey (storage flat) (storage (Layout.planar flat))
#guard !Fold.sameKey (storage flat) (storage { flat with params := [0] })

def hinted (r : Rec) : Decl :=
  let d := requested `a .ret
  { d with ret := d.ret.annotate (.inferred (.struct (.lean .natTy) r)) }

#guard !Fold.sameKey (hinted flat) (hinted { flat with params := [0] })

def caller (n g : Lean.Name) : Decl :=
  let out := Place.TL.stated .u64Ty .obj
  let c := Conversion.coerce .u64Ty .u64 .obj (.arg g 0) none
  { name := n, made := [(`base, .fast)], formals := [{ x := 0, tl := .u64 }], ret := out, body :=
    .let 1 out false (.conv (.ofPlan c) 0) <|
    .let 2 out false (.call g [1]) (.ret 2) }

def callee (n : Lean.Name) (assumed := false) : Decl :=
  let out := Place.TL.stated .u64Ty .obj
  { name := n, made := [(`base, .fast)], formals := [{ x := 0, tl := out, assumed }], ret := out, body := .ret 0 }

def distinct (d : Decl) (change : Decl → Decl) : Bool :=
  let d' := change { d with name := `b }
  let result := (folded [d, d']).1
  result.decls.map (·.name) == [d.name, d'.name] && result.decls.map Decl.keySig == [d.keySig, d'.keySig]

#guard distinct (callee `a) fun d => { d with ret.key := signed }
#guard distinct (callee `a) fun d => { d with formals := [{ x := 0, tl := .stated signed .obj }] }
#guard distinct (callee `a true) fun d => { d with formals := [{ x := 0, tl := .stated signed .obj, assumed := true }] }
#guard distinct (caller `a `g) fun d => d.mapTL fun x t => if x == 2 then { t with key := signed } else t

def linked := folded [caller `a `g, caller `b `h, callee `g, callee `h]
#guard linked.2.size == 2
#guard (linked.1.decls.flatMap (Rep.events (.of linked.1))).map (·.plan.edge) == [.arg `g 0]

def redirects := folded [requested `a (.arg `r 0), requested `b (.arg `t 0),
  caller `r `g, caller `s `h, caller `t `h, callee `g, callee `h]
#guard redirects.1.decls.map (·.name) == [`a, `r, `g]
#guard (plans redirects.1).map (·.edge) == [.arg `r 0, .arg `g 0]

def recursive := folded [caller `a `a, caller `b `b, caller `c Fold.selfName]
#guard recursive.1.decls.map (·.name) == [`a, `c]
#guard (plans recursive.1).map (·.edge) == [.arg `a 0, .arg Fold.selfName 0]

def join (n : Lean.Name) (k : Ty.Lean) : Decl :=
  { callee n with body := .jp 0 [(1, .stated k .obj)] {} (.ret 1) (.jmp 0 [0]) }
#guard (folded [join `a signed, join `b .u64Ty, join `c signed]).1.decls.map (·.name) == [`a, `b]

def planRefs (n g : Lean.Name) : Decl :=
  let withPlan (edge : Conversion.Edge) (x : Var) : Expr :=
    .conv { src := .obj, dst := .obj, edge := some edge } (.of x)
  { callee n with
    formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .let 1 .internal false (withPlan (.arg g 1) 0) <| .let 2 .internal false (withPlan (.result g) 1) <|
      .jp 3 [(4, .internal)] {} (.let 5 .internal false (withPlan (.capture g 0) 4) (.ret 5)) (.jmp 3 [2]) }

def planMerge := folded [planRefs `a `h, planRefs `b `g, callee `g, callee `h]
#guard planMerge.1.decls.map (·.name) == [`a, `g]
#guard Fold.sameKey planMerge.1.decls.head! (planRefs `a `g)

def boxes (lits : Std.HashMap Var UInt64) :=
  RC.staticBoxes (fun _ => none) lits {} {} (candidate `a .u64Ty).body
#guard match boxes {} with
  | .let _ t _ (.conv c _) _ => c.kind t.key == .box && c.planned
  | _ => false
#guard match boxes (({} : Std.HashMap Var UInt64).insert 0 17) with
  | .let _ t _ (.lit (.boxed .u64 17)) _ => t.key == .u64Ty
  | _ => false

def cmpEvents (src : Place.TL) : List Rep.Event :=
  let out := Place.TL.stated .boolTy .obj
  let d : Decl :=
    { name := `cmp, formals := [{ x := 0, tl := src }], ret := out, body :=
      .let 1 out false (.conv (.ofPlan (Conversion.coerce .boolTy .u8 .obj .ret none)) 0) (.ret 1) }
  Rep.events (.of { decls := [d] }) d

#guard (cmpEvents .bool).map (·.stale) == [false]
#guard (cmpEvents .u8).map (·.stale) == [false]
#guard (cmpEvents .u64).map (·.stale) == [true]
#guard (cmpEvents .bool).map (·.plan.src.key) == [.boolTy]
#guard (cmpEvents .u8).map (·.plan.src.key) == [.u8Ty]

def pair := Ty.struct (.lean (.const `Pair)) (Layout.leanRec 0 [(.obj 0, .obj), (.obj 1, .obj)])

def pairBox := Conversion.coerce (.const `Pair) pair .obj .ret none

def afterReuse (c : Conversion) (sh : Reuse.Shape := (2, 0, 0)) : Program :=
  let out := Place.TL.stated pairBox.dst.key .obj
  let body := Code.let 2 (.stated pairBox.src.key pair) false (.mk [0, 1]) <|
    .let 4 out false (.conv (.ofPlan c) 2) (.ret 4)
  let (body, _) := Reuse.S (Reuse.mksOf {} body) 3 sh 0 {} body
  { decls := [{ name := `pair, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }, { x := 3, tl := .internal }], ret := out, body }] }

#guard plans (afterReuse pairBox (1, 0, 0)) == [pairBox]

end FoldConversionIr
