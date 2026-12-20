import Leaner.Annot.Expect
inductive Node where
  | ch (c : Nat)
  | lookB (neg : Bool) (n : Node)
  | cat (ns : List Node)

abbrev Caps := Array (Option (Nat × Nat))
abbrev R := Option (Nat × Caps)

mutual
@[expect decl] partial def go (s : Array Nat) (n : Node) (i : Nat) (caps : Caps) (k : Nat → Caps → R) : R :=
  match n with
  | .ch c => match s[i]? with
    | some x => if x == c then k (i + 1) caps else none
    | none => none
  | .lookB neg body =>
    let hit := (List.range (i + 1)).findSome? fun d => go s body (i - d) caps fun j c => if j == i then some (j, c) else none
    match hit with
    | some (_, c) => if neg then none else k i c
    | none => if neg then k i caps else none
  | .cat ns => goSeq s ns i caps k
@[expect decl] partial def goSeq (s : Array Nat) (ns : List Node) (i : Nat) (caps : Caps) (k : Nat → Caps → R) : R :=
  match ns with
  | [] => k i caps
  | n :: rest => go s n i caps fun j c => goSeq s rest j c k
end

def run (s : Array Nat) (n : Node) (i : Nat) : Option Nat := (go s n i #[none] fun j c => some (j, c)).map (·.1)

@[expect run,
  c "___hpl__fwd___hpl__fuse__[0-9]+",
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\t" "^oracle\\tsummary\\t.*\\tfacts=0\\t" under "!-T no-roots",
  oracle "^oracle\\tsummary" of "tests/fuzz/fuzz-failures/seed-4397571.lean" under "!-T no-roots",
  oracle "^oracle\\tbug\\t.*\\tpass=hoist\\treason=ir check: .*\\(HINT" of "tests/fuzz/fuzz-failures/seed-4397571.lean" under "!-T no-roots -T plant=hoist:hint",
  oracle "^oracle\\tbug\\t.*\\tpass=(\\t|[^h\\t]|h(\\t|[^o\\t])|ho(\\t|[^i\\t])|hoi(\\t|[^s\\t])|hois(\\t|[^t\\t])|hoist[^\\t])" of "tests/fuzz/fuzz-failures/seed-4397571.lean" under "!-T no-roots -T plant=hoist:hint" × 0,
  oracle "CALLHINT" of "tests/compile/ListPred.lean" under "!-T no-roots" × 0,
  oracle "CALLHINT" of "tests/compile/MapLoop.lean" under "!-T no-roots" × 0,
  oracle "^oracle\\tbug\\t.*\\tstep\\tpass=argproj\\treason=ir check: in `step`, x_[0-9]+ := `List\\.head\\?[^`]*` .*inferred hint Option P .*result type Option lcAny \\(CALLHINT"
    "^oracle\\tbug\\t.*\\tstep\\tpass=argproj\\treason=ir check: in `step`, x_[0-9]+ := `List\\.getLast\\?[^`]*` .*inferred hint Option P .*result type Option lcAny \\(CALLHINT" of "tests/compile/ListPred.lean" under "!-T no-roots -T plant=argproj:hint",
  oracle "^oracle\\tfact\\t.*\\tgo\\tpass=narrow\\treason=natSmall of x_[0-9]+: not shown to be a tagged scalar \\(I8\\)" under "!-T no-roots -T plant=narrow:fact",
  oracle "^oracle\\tfact\\t.*\\tpass=(import|callpat|argproj|inline|closure|inline-late|fuse|trmc|kjp|tuple|version)\\t" under "!-T no-roots -T plant=narrow:fact" × 0,
  oracle "^oracle\\tsummary" of "tests/compile/Closed.lean" under "!-T no-roots",
  oracle "^oracle\\tsummary" of "tests/compile/NestHoist.lean" under "!-T no-roots",
  oracle "^oracle\\tsummary" of "tests/run/AnyParam.lean" under "!-T no-roots",
  oracle "^oracle\\tsummary" of "tests/run/Linear.lean" under "!-T no-roots",
  oracle "which is not bound" under "!-T no-roots" × 0,
  oracle "which is not bound" of "tests/compile/Closed.lean" under "!-T no-roots" × 0,
  oracle "which is not bound" of "tests/compile/NestHoist.lean" under "!-T no-roots" × 0,
  oracle "which is not bound" of "tests/run/AnyParam.lean" under "!-T no-roots" × 0,
  oracle "which is not bound" of "tests/run/Linear.lean" under "!-T no-roots" × 0,
  sh "tests/fuzz/fuzz.sh --files tests/fuzz/fuzz-failures/seed-4391363.lean"]
def main : IO Unit := do
  let s := #[1, 2, 3, 2, 1]
  let pats := [Node.cat [.lookB false (.ch 2), .ch 3], .cat [.lookB true (.ch 2), .ch 3], .cat [.lookB false (.cat [.ch 1, .ch 2]), .ch 3],
    .lookB true (.ch 9), .cat [.ch 2, .lookB false (.cat [.ch 3, .ch 2]), .ch 1]]
  for p in pats do
    for i in [0:6] do
      IO.println s!"{run s p i}"
