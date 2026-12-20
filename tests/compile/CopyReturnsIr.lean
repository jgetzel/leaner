import Leaner.Annot.Expect
import Hpl.Front.Import.Clone
import Hpl.Front.DeclEq

open Hpl Hpl.Import

@[expect elab] def hinted (t : Ty) : Place.TL := (.internal : Place.TL).setHint (some t)

def worker (name : Lean.Name) (t : Ty) (body : Code) : Decl :=
  { name, formals := [{ x := 0, tl := .u8 }], ret := hinted t, body }

def forward (name target : Lean.Name) (t : Ty := .u8) : Decl :=
  worker name t (.let 1 (hinted t) false (.call target [0]) (.ret 1))

def branch (target : Lean.Name) : Decl :=
  worker `branch .u8 (.cases 0 [(0, .let 3 (hinted .u8) false (.call `b [0]) (.ret 3))]
    (some (.let 1 (hinted .u8) false (.call target [0]) (.ret 1))))

def graph (target : Lean.Name) : Array Decl :=
  #[worker `caller .u8 (.let 4 (hinted .u8) false (.call `branch [0]) <|
      .let 2 (hinted .u32) false (.call `branch [0]) <|
      .let 3 (.internal) false (.call `branch [0]) <|
      .let 1 (hinted .u8) false (.call `branch [0]) (.ret 1)),
    branch target, forward `b `c, forward `c `leaf, worker `leaf .u64 (.ret 0), worker `other .u32 (.ret 0)]

def runGraph (target : Lean.Name) : Array Decl := retsFromCopies {`branch, `b, `c} (graph target)

def inferredBinders (d : Decl) : List Var :=
  d.binders.filterMap fun (x, t) => t.inferred.map fun _ => x

#guard (runGraph `leaf).map (·.ret.want) == #[some .u8, some .u64, some .u64, some .u64, some .u64, some .u32]
#guard (runGraph `leaf).map inferredBinders == #[[4, 1], [3, 1], [1], [1], [], []]
#guard (runGraph `leaf).map (·.ret.inferred.isSome) == #[false, true, true, true, false, false]
#guard [1, 2, 3, 4].map (fun x => (runGraph `leaf)[0]!.wants[x]?) == [some .u64, some .u32, none, some .u64]
#guard (runGraph `other)[0]! == (graph `other)[0]!
#guard (runGraph `other)[1]!.ret.want == some .u8 && inferredBinders (runGraph `other)[1]! == [3]
#guard (runGraph `absent)[1]!.ret.want == some .u8 && !(runGraph `absent)[1]!.ret.inferred.isSome

def cycle := retsFromCopies {`a, `b, `c} #[forward `a `b .u8, forward `b `c .u32, forward `c `a .u64]

#guard cycle.map (·.ret.want) == #[some .u64, some .u32, some .u64]
#guard cycle.map inferredBinders == #[[1], [1], [1]]
#guard cycle.all fun d => d.ret.inferred == d.ret.want

def inferredTL : Place.TL := Place.TL.internal.addHint (.inferred .u8)

#guard ((hinted .u64).addHint (.inferred .u8)).annotation == .stated .u64
#guard (inferredTL.relay .u8).annotation == .inferred .u8
#guard (inferredTL.produced .u8).annotation == .absent
#guard (inferredTL.setHint (some .u32)).annotation == .stated .u32
