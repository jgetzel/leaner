module

public import Hpl.Pass.Facts
public import Hpl.Pass.Linkage
public import Hpl.Pass.Redirect
public import Hpl.Pass.PassM
import Hpl.Pass.JpOwnership
public import Hpl.Pass.UniqueTypes
import Hpl.Front.Fresh
import Hpl.Front.Par
public import Hpl.Pass.Unique.Facts
public import Gear.Dedup
public import Hpl.Front.Import.Clone
public import Hpl.Pass.Unique.Modes
public import Hpl.Pass.Unique.Roots
import Hpl.Front.TargetIR
import Hpl.Pass.Report
import Hpl.Pass.Unique
open Gear

public section

namespace Hpl.Nonblocking

open Lean

private def roots (p : Program) (rt : List (Name × Name)) : List (Name × Name) :=
  let bb := Fresh.byBase p.decls
  rt.filterMap fun (f, r) => if f == r then some (Unique.codeOf bb r, r) else none

private def checked (p : Program) (rt : List (Name × Name)) (stop : Name → Bool := fun _ => false) : List (Decl × Name) :=
  let seen := (Graph.visit (Unique.callGraph p stop) (roots p rt)).1
  p.decls.filterMap fun d => (seen[d.name]?).map (d, ·)

private def reuseCandidates (scope : Pipeline.FactScope) (p : Program) (rt : List (Name × Name)) (stop : Name → Bool) : Program :=
  let entries := (roots p rt).map (·.1)
  let region := Graph.reach (Unique.callGraph p stop) entries
  let uses := Unique.uniqUses (p.withDecls (p.decls.filter fun d => region.contains d.name))
  p.mapDecls fun d =>
    if entries.contains d.name || !d.internal || !scope.isInst d || scope.rcFixed d.name || scope.called d.name then d else
    let formals := d.formals.zipIdx.map fun (a, i) =>
      if a.borrowed || a.lent || a.mode.isSome || !a.tl.lay.isObj || !uses.contains (d.name, i) then a
      else { a with mode := some (Unique.reuseMode p.datas a.tl) }
    { d with formals }

def order (c : Code) : List Code := c.collect fun
  | .jp .. => []
  | c => [c]

private def boxedScalars (body : Code) (word : Nat := 64) : List Var :=
  (order body).filterMap fun
    | .let x _ _ (.op (.arr .size _) _) _ => some x
    | .let x _ _ (.lit (.nat n)) _ => if n < 2 ^ (word - 1) then some x else none
    | .let x _ _ (.lit .erased) _ => some x
    | .let x t _ (.conv c _) _ =>
      match c.kind t.key with
      | .box => if Target.boxTagged word c.held then some x else none
      | .natBox => some x
      | .unbox | .rebox | .natSmall | .retag | .reshape => none
    | .let x _ _ (.prim g _) _ => if Target.toNatTagged word g then some x else none
    | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable .. | .inc .. | .dec .. | .let _ _ _ (.lit (.bool ..)) _ | .let _ _ _ (.lit (.int ..)) _ | .let _ _ _ (.lit (.f64 ..)) _ | .let _ _ _ (.lit (.f32 ..)) _ | .let _ _ _ (.lit (.str ..)) _ | .let _ _ _ (.lit (.boxed ..)) _ | .let _ _ _ (.lit (.static ..)) _ | .let _ _ _ (.var ..) _ | .let _ _ _ (.call ..) _ | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.proj ..) _ | .let _ _ _ (.pap ..) _ | .let _ _ _ (.ap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk ..) _ | .let _ _ _ (.field ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.op ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _ | .let _ _ _ (.wide ..) _ => none

private def assumed (d : Decl) (c : Code) (e : Diag) : Diag :=
  match c with
  | .let x .. =>
    match (d.srcs.lookup x).bind (·.assume) with
    | some (l, col) => if e.severity == .error then { e with id := .noAllocAssumed, severity := .note, msg := s!"assumed, not checked: {e.msg} (`assume_no_alloc` at {l}:{col})", hint := some s!"assume_no_alloc at {d.srcs.lookup x |>.map (·.fn) |>.getD .anonymous}:{l}:{col}" } else e
    | none => e
  | _ => e

private def allocDiag (en? : Option Unique.Entry) (what : String) : Option (DiagId × String) :=
  match en? with
  | some en => if en.alloc == Unique.Alloc.grow then some (.noAllocGrow, what) else if en.alloc == Unique.Alloc.alloc then some (.noAllocAlloc, what) else none
  | none => none

def check (p : Program) (rt : List (Name × Name)) (scalars : List (Name × List Nat) := []) (noAlloc := false)
    (stop : Name → Bool := fun _ => false) (big : List Diag := []) (hplRt := false) (word : Nat := 64)
    (uniqueParam : Name → Var → Bool := fun _ _ => false) : List Diag := Id.run do
  let bb := Fresh.byBase p.decls
  let rt := if !noAlloc then rt else rt.filter fun (f, r) => f != r || p.callbacks.any (·.fn == r) || !(bb[(r, Made.refined)]?.any fun c => rt.any (·.1 == c))
  let fns := checked p rt (if noAlloc then stop else fun _ => false)
  let par := if noAlloc then Par.sites p else []
  let parIn (d : Decl) (callee : Name) := par.contains (d.name, callee)
  let drivers := NameSet.ofList (par.map (·.2))
  let specBase (d : Decl) : Option Decl :=
    ((d.name :: d.made.map (·.1)).find? drivers.contains).bind p.decl?
  let tgtOf (d : Decl) : Option Var := (Par.kind? d).bind fun k => (d.formals[k.target d.formals.length]?).map (·.x)
  let tgtProved (s : Decl) : Bool := (tgtOf s).any fun x => uniqueParam s.name x || s.assumed.contains x
  let ownWrites (d : Decl) : Unique.VarSet := if !hplRt then {} else match specBase d, tgtOf d with
    | some s, some x =>
      if !tgtProved s then {} else
      let jumps : Graph Var := (RC.jumpPairs {} d.body).foldl (fun g (q, y) => g.insert y (q :: g.getD y [])) {}
      Graph.reach jumps [x]
    | _, _ => {}
  let attr := if noAlloc then "@[no_alloc]" else "@[nonblocking]"
  let consts := RC.constsOf p
  let onces := RC.oncesOf p
  let frozen := RC.frozenIn consts onces word
  let mut out := []
  let rp := Report.Prog.of p
  for (d, r) in fns do
    let fs := Report.findingsOf rp d
    let writes := Thunk.mk fun _ => ownWrites d
    let sc := (frozen d).toList ++ boxedScalars d.body word ++ ((scalars.lookup d.name).getD []).filterMap fun i => d.formals[i]?.bind fun p => if p.tl.lay matches .obj then some p.x else none
    let err (id : DiagId) (msg hint : String) (site : String) (node : Option Nat := none) : Diag :=
      { id, fn := d.name, node, site := some site, msg, hint := some hint,
        other := some (s!"{r}@0", if r == d.name then s!"{r} is `{attr}`" else s!"{d.name} runs inside `{attr}` {r}"),
        fix := .remove r.toString none attr }
    for f in fs do
      let c := f.code
      if !noAlloc && (match c with | .inc x _ _ | .dec x _ => sc.contains x | .let .. | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable .. => false) then continue
      let err := fun id msg hint => err id msg hint f.site (if noAlloc then some f.node else none)
      if f.tag == .call && (c matches .let _ _ _ (.op (.clo (.call _)) _) _) then continue
      let e? := if noAlloc then match f.event with
        | .leanCall .. | .apply _ => if f.event.callee?.any Unique.ofNatOp then none else some (err .noAllocCall s!"Lean-compiled code or a closure is called at {f.site} ({f.detail})" "call a function hpl compiles (this module), not a closure or Lean-compiled code")
        | .call callee _ =>
            if parIn d callee && hplRt then
              match Par.callee? p callee, p.decl? callee with
              | some .join, _ => none
              | _, some s => if tgtProved s then none
                else some (err .noAllocCopy s!"{f.site} runs the parallel loop {callee}, whose driver makes its array exclusive (`hpl_ensure_exclusive`): a copy (allocated) if it is shared, and the array is not proved unique at every call"
                  "make the array unique where it is made (`unique` on the parameter that holds it), or `copy` it once outside the region")
              | _, none => some (err .noAllocCall s!"{f.site} runs the parallel loop {callee}, whose specialisation is not in the program: not checked as allocation-free"
                  "move it into this module")
            else if parIn d callee then
              some (err .noAllocAlloc s!"{f.site} runs the parallel loop {callee} through its driver (`hpl_par_` of {callee}), which allocates under --runtime lean: Lean's task for each thread it starts; under --runtime leaner it allocates nothing"
                "build with --runtime leaner, call the parallel loop outside the `@[no_alloc]` region, or write it as a serial loop")
            else if fns.any (·.1.name == callee) then none
            else if stop callee then some { (err .noAllocCold s!"{f.site} calls `@[cold]` {callee}: the region does not enter it; a step that runs it may allocate"
              s!"remove `@[cold]` from {(callee.components.takeWhile (!·.toString.startsWith "_")).foldl (· ++ ·) Name.anonymous} to have it checked") with severity := .note }
            else some (err .noAllocCall s!"{callee} is called at {f.site} and is not checked as allocation-free" "move it into this module")
        | .uniq _ => if (Report.uniqTarget rp c).any writes.get.contains then none else some (err .noAllocCopy s!"{f.site} writes in place to a value not proved unique ({f.detail}): it is copied (allocated) if shared"
            "make the value unique where it is made (`unique` on the parameter that holds it), or `copy` it once outside the region")
        | .box _ | .unbox _ | .conv _ => if !f.alloc then none else
          let why := match c with
            | .let _ _ _ (.conv cv _) _ => (cv.reuse?.map fun (o : Operand) => s!"; the box x_{o.var} it reuses is not proved unique, and a shared one is replaced by a new box").getD ""
            | _ => ""
          some (err .noAllocBox s!"{f.site} converts to or from Lean's layout, which allocates ({f.tag.name} {f.detail}){why}" "keep the value in a type hpl holds by value (an Array of a structure of scalars, FloatArray)")
        | .alloc _ | .inc _ | .dec _ | .bounds _ | .bignum _ | .reset _ | .free _ => if !f.alloc then none else
          let hint := match c with
            | .let _ _ _ (.reuse tok ..) _ =>
              let rs := fs.find? fun f' => match f'.code with | .let v _ _ (.reset ..) _ => v == tok | _ => false
              s!"the cell x_{tok} reset at {(rs.map (·.site)).getD "?"} is not proved unique: make it unique where it enters the region"
            | _ => "preallocate in the caller"
          some (err .noAllocAlloc s!"{f.site} allocates ({f.tag.name} {f.detail})" hint)
        else match f.event with
        | .dec _ => some (err .nbFree s!"a reference is released at {f.site}: it frees the object when the count reaches zero, and is a count operation"
            "consume the value in the caller, or pass it borrowed (@&) and return nothing that holds it")
        | .reset _ => some (err .nbFree s!"a cell is reset at {f.site}, which frees its fields" "keep the value in the caller")
        | .inc _ => some (err .nbCount s!"a reference count is incremented at {f.site}; the object may be shared with another thread"
            "return or store only values the function owns uniquely (`unique`), never a borrowed one")
        | .leanCall .. | .apply _ => some (err .nbCall s!"Lean-compiled code or a closure is called at {f.site} ({f.detail})" "call only @[nonblocking] functions")
        | .call callee _ => if fns.any (·.1.name == callee) then none
            else some (err .nbCall s!"{callee} is called at {f.site} and is not checked as nonblocking" s!"mark {callee} `@[nonblocking]`")
        | .alloc _ | .box _ | .unbox _ | .uniq _ | .bounds _ | .bignum _ | .free _ | .conv _ => if f.alloc then some (err .nbAlloc s!"{f.site} allocates ({f.tag.name} {f.detail})" "preallocate in the caller") else none
      if let some e := e? then out := out ++ [if noAlloc then assumed d c e else e]
    if noAlloc then
      for (n, c) in Unique.nodes 1 d.body do
        let some (id, what) := (match c with
          | .let _ _ _ (.op (.arr op _) _) _ => if op matches .push | .append then some (DiagId.noAllocGrow, s!"array {(s!"{repr op}").replace "Hpl.AOp." ""}") else none
          | .let _ _ _ (.op o _) _ => allocDiag (Unique.opEntry? o) (o.name?.map toString |>.getD "")
          | .let _ _ _ (.prim g _) _ => allocDiag ((p.ext? g).bind Unique.entry?) (toString g)
          | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable .. | .inc .. | .dec .. | .let _ _ _ (.lit ..) _ | .let _ _ _ (.var ..) _ | .let _ _ _ (.call ..) _ | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.proj ..) _ | .let _ _ _ (.conv ..) _ | .let _ _ _ (.pap ..) _ | .let _ _ _ (.ap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk ..) _ | .let _ _ _ (.field ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _ | .let _ _ _ (.wide ..) _ => none) | continue
        out := out ++ [assumed d c (err id s!"{what} at {d.name}@{n} may allocate" "preallocate in the caller and write with `set`" s!"{d.name}@{n}" (some n))]
    for (n, c) in Unique.nodes 1 d.body do
      if let .let _ _ _ (.lit (.nat v)) _ := c then
        if v ≥ 2 ^ (word - 1) then
          let e := err (if noAlloc then .noAllocBignum else .nbAlloc)
            s!"the Nat literal {v} at {d.name}@{n} is a big number object on a {word}-bit target, allocated when it is made" "a fixed-width type" s!"{d.name}@{n}" (some n)
          out := out ++ [if noAlloc then assumed d c e else e]
  out := out ++ big.filter fun e => fns.any fun (d, _) => d.name == e.fn || d.madeAs .hpl == some e.fn
  if noAlloc then
    for (r, _) in rt.filter fun (f, r) => f == r do
      let n := (fns.filter (·.2 == r)).length
      let k := (out.filter fun e => e.id == .noAllocCold && (e.other.map (·.1)) == some s!"{r}@0").length
      let a := (dedup ((out.filter fun e => e.id == .noAllocAssumed && (fns.any fun (d, r') => r' == r && d.name == e.fn)).filterMap (·.hint))).length
      let w := (fns.filter (·.2 == r)).foldl (fun s (d, _) => s + (par.filter (·.1 == d.name)).length) 0
      let msg := s!"`@[no_alloc]` {r}: {n} function(s) of the final code checked, no allocation; it rests on {k} excluded call(s) of `@[cold]` functions and {a} `assume_no_alloc`(s)" ++
        (if w == 0 then "" else s!"; {w} parallel call(s), whose workers' first start (a platform thread each, once per program) is outside the promise")
      let d : Diag := { id := .noAllocChecked, fn := r, msg, fix := .remove r.toString none "@[no_alloc]" }
      out := out ++ [{ d with site := some s!"{r}@0", severity := .note }]
  return out

structure In where
  unique : Option Unique.Result
  cold : List Name
  scope : Pipeline.FactScope
  nbKept : List (Name × Name × List Var × List Nat)

end Hpl.Nonblocking

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

structure FactsP where
  gates : Gates
  rtHpl : Bool
  rtPlatform : String
  rtMissing : List (String × String)
  word : Nat
  strict : Bool
  rules : Unique.Rules

def facts : Pass Nonblocking.In (Array Diag) phC phF :=
  let ks : List Knob := [.unique]
  withJpContracts {
    name := "facts"
    Params := FactsP
    params c t := { gates := gates ks c, rtHpl := c.pre.rtHpl, rtPlatform := c.pre.rtPlatform, rtMissing := c.pre.rtMissing, word := c.flags.word, strict := c.flags.strict, rules := Unique.Rules.of t }
    finish := .snapS
    run := fun prm i prog => do
      let off := prm.gates.off
      let ures := i.unique.getD default
      let cold := Unique.coldOf i.cold
      let rdiags := Nonblocking.check prog ures.nb (i.nbKept.map fun (f, _, _, ps) => (f, ps)) (word := prm.word)
      unless rdiags.isEmpty do
        throw (.diags rdiags none s!"leaner: {rdiags.length} nonblocking error(s); nothing written")
      let gaps := if off .unique then [] else Unique.annotGaps prog
      unless gaps.isEmpty do
        if prm.strict then
          throw (.diags (gaps.map fun g => { g with severity := .error }) none s!"leaner: {gaps.length} unused `unique` annotation(s) (--strict); nothing written")
        else item (.warn gaps)
      let factsOf := i.scope.facts prm.rules
      let facts : Unique.FactsResult := if off .unique then { prog } else factsOf prog
      if let some e := facts.broken then throw (.msg e.text)
      let prog := facts.prog
      let prog := Import.rtRedirectChecked prog fun c => (Prim.twinsOf c).unchecked
      let prog := Check.pruneProgram prog
      if prm.rtHpl then
        let syms := (Prim.redirects (· == Prim.When.hpl)).map (·.1)
        let left := prog.exts.filter fun e => (match e.kind with | .standard c => syms.contains c | _ => false) &&
          prog.decls.any fun d => (Import.prims d.body).contains e.name || (Import.papCalls d.body).contains e.name
        unless left.isEmpty do
          throw (.msg s!"leaner: internal error: --runtime leaner left calls of {left.map (·.name)} (runtime functions HplRt.IO replaces); use --runtime lean")
        let shim : Std.HashMap Name (String × String) := prog.exts.foldl (fun m e => match e.kind with
          | .standard c => match prm.rtMissing.lookup c with | some g => m.insert e.name (c, g) | none => m
          | _ => m) {}
        let users := if shim.isEmpty then [] else prog.decls.filterMap fun d =>
          (Import.prims d.body ++ Import.papCalls d.body).findSome? fun g => (shim[g]?).map fun s => (d.name, g, s)
        unless users.isEmpty do
          let callers : Std.HashMap Name (List Name) := prog.decls.foldl (init := {}) fun m d =>
            (d.body.callees ++ Import.papCalls d.body).foldl (fun m g => m.insert g (d.name :: m.getD g [])) m
          let rtName (n : Name) : String :=
            match (Prim.redirects (· == Prim.When.hpl)).find? (·.2 == n) with
            | some (c, _) => s!"{n} ({c})"
            | none => toString n
          let path (u : Name) : List Name := Id.run do
            let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert u
            let mut q : Array (Name × List Name) := #[(u, [u])]
            let mut i := 0
            while i < q.size do
              let (n, p) := q[i]!
              i := i + 1
              if !(`HplRt).isPrefixOf n then return p
              for c in callers.getD n [] do
                unless seen.contains c do
                  seen := seen.insert c
                  q := q.push (c, c :: p)
            return [u]
          let paths := users.map fun (u, g, c, grp) => (path u, g, c, grp)
          let fromProg := paths.filter fun (p, _) => p.head?.any (!(`HplRt).isPrefixOf ·)
          let shown := dedup (if fromProg.isEmpty then paths else fromProg)
          let firsts := shown.foldl (fun acc x => if acc.any (·.2.2.2 == x.2.2.2) then acc else acc ++ [x]) []
          let shown := firsts ++ shown.filter (!firsts.contains ·)
          let lines := shown.take (max 4 firsts.length) |>.map fun (p, g, c, grp) =>
            s!"leaner: --runtime leaner: {" → ".intercalate (p.map rtName)} calls {g} ({c}) of the group {grp}, which the platform {prm.rtPlatform} lacks (runtime/platform/{prm.rtPlatform}.desc); nothing written"
          let more := if shown.length > max 4 firsts.length then s!"\nhpl: --runtime leaner: and {shown.length - max 4 firsts.length} more path(s) to the platform's missing groups" else ""
          throw (.msg ("\n".intercalate lines ++ more))
      let aprog := if off .unique && !ures.na.isEmpty then
          Check.pruneProgram (factsOf (Nonblocking.reuseCandidates i.scope prog ures.na cold)).prog
        else prog
      let (anotes, adiags) := (Nonblocking.check aprog ures.na (noAlloc := true) (stop := cold) (big := ures.naBig) (hplRt := prm.rtHpl) (word := prm.word)
        (uniqueParam := fun f x => ures.inferred.any fun i => i.fn == f && i.params.any fun (y, o) => y == x && o == some "u")).partition (·.severity == .note)
      unless adiags.isEmpty do
        throw (.diags adiags (some aprog) s!"leaner: {adiags.length} no_alloc error(s); nothing written")
      return (.out (← logged (prog, facts.log)), anotes.toArray) }

end Hpl.Pipeline.Passes
