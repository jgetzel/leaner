module

public import Hpl.Pass.UniqueTypes
import Hpl.Front.Fresh
import Hpl.Pass.Unique.Lattice
open Gear

public section

namespace Hpl.Unique

open Std

def factOf (c : Ctx) (n : Nat) (x : Var) (st : St) (param : String := "") : Fact :=
  let base : Fact := { fn := c.d.name, node := n, var := x, st := sig st, name := (srcName c x).getD "" }
  match st with
  | .uniq _ _ => { base with kind := "unique", why := if param.isEmpty then "the only reference: a fresh value, or moved in from a unique one" else param }
  | .pend p i .. => { base with kind := "borrowed", why := s!"field {i} read from {nm c p}; an alias into that cell while it is live" }
  | .sh o => { base with kind := "shared", why := toString o.what, origin := some o.id, originNode := o.node }

def diag (id : DiagId) (n : Nat) (x : Option Var) (msg : String) (fix : Diag.Fix) (other : Option (String × String) := none)
    (hint : Option String := none) : M Unit := do
  let c ← read
  let d : Diag := { id, fn := c.d.name, node := some n, var := x.map fun x => (s!"x_{x}", srcName c x), msg, other, fix, hint }
  modify fun s => { s with diags := s.diags.push d }

def copyFix (c : Ctx) (n : Nat) (x : Var) : Diag.Fix := .copy (toString (site c n)) (toString (nm c x))

def argFix (c : Ctx) (o : Origin) (x : Var) : Diag.Fix :=
  let arg := toString o.arg
  .copy (toString (site c o.node)) (if arg.isEmpty then toString (nm c x) else arg)

def sharedId (o : Origin) : DiagId := .shared o.id.text

def notUnique (n : Nat) (x : Var) (o : Origin) (why : String) : M Unit := do
  let c ← read
  let what := toString o.what
  let msg := s!"{why} needs {nm c x} unique, but {what}"
  let other := (toString (site c o.node), what)
  match o.id with
  | .param =>
    let ref := toString o.ref
    let fix : Diag.Fix := if ref != "" then
        .annotate c.d.name.toString ref "_"
      else copyFix c n x
    diag (sharedId o) n x msg fix other (hint := s!"or copy {nm c x} at {site c n}")
  | .global => diag (sharedId o) n x msg (.copy other.1 (toString o.ref)) other
  | .alias => diag (sharedId o) n x msg (argFix c o x) other
                 (hint := s!"reorder so that the owned use at {site c o.node} is the last use")
  | .join => diag (sharedId o) n x msg (argFix c o x) other
  | .call => diag (sharedId o) n x msg (copyFix c n x) other
                (hint := "annotate the callee's result `unique` if hpl compiles it")
  | .retained => diag (sharedId o) n x msg (copyFix c n x) other
                    (hint := "compile the callee with hpl (--decl) so its summary is known")
  | .field => diag (sharedId o) n x msg (copyFix c n x) other
                 (hint := "take it out (Array.swapAt, or a move-out of a cell that dies before)")
  | .oobPath => diag (sharedId o) n x msg (.copy other.1 "the target (a whole-array copy at every call: costly in a loop or recursion)") other
                    (hint := "prove the index in range (then the checked form is exclusive always)")
  | .captured => diag (sharedId o) n x msg (copyFix c n x) other (hint := "pass it as an argument of the function instead")
  | .elem | .closure => diag (sharedId o) n x msg (copyFix c n x) other

mutual
def spineWhy (rec : List (Nat × List Nat)) (x : String) (n : Nat) : St → Origin
  | .uniq sp fs =>
    let first : Origin := { id := .field, node := n, what := reason!"the tail of {x} (a field of its own type) is shared: {x} is unique only in its first cell" }
    let ws := spineWhyL rec x n fs
    ((rec.flatMap (·.2)).filterMap fun i => match fs.lookup i with
      | some s => if spineOk rec s then none else ws.lookup i
      | none => if sp.isSome then none else some first).headD first
  | .sh o | .pend _ _ _ _ o => o
def spineWhyL (rec : List (Nat × List Nat)) (x : String) (n : Nat) : List (Nat × St) → List (Nat × Origin)
  | [] => []
  | (i, s) :: r => (i, spineWhy rec x n s) :: spineWhyL rec x n r
end

def noAllocErr (id : DiagId) (n : Nat) (message : String → String × String) : M Unit := do
  let c ← read
  if let some r := c.nbRoot.get? c.d.name then
    let why := if r == c.d.name then s!"{r} is `@[nonblocking]`" else s!"{c.d.name} is called by `@[nonblocking]` {r}"
    let (msg, hint) := message (toString (site c n))
    diag id n none msg (.remove r.toString none "@[nonblocking]") (other := (s!"{r}@0", why)) (hint := hint)

def layoutAllocErr (id : DiagId) (n : Nat) (message : String → String × String) : M Unit := do
  unless (← read).nbRoot.contains (← read).d.name do noAllocErr id n message

def annotDiags (d : Decl) (noinline : Lean.Name → Bool) (derived : Bool) : List Diag := Id.run do
  let mut out := []
  let dn := d.name
  let nmOf (x : Var) := ((d.names.lookup x).map toString).getD s!"x_{x}"
  let mk (id : DiagId) (x : Option Var) (msg : String) (fix : Diag.Fix) (hint : Option String := none) : Diag :=
    { id, fn := d.name, var := x.map fun x => (s!"x_{x}", (d.names.lookup x).map toString), msg, fix, hint }
  let ws := d.wants
  let valueTy (x : Var) (t : Ty) := !t.holds || (ws[x]? matches some (.struct ..))
  let tyName (x : Var) (t : Ty) := match ws[x]? with | some u@(.struct ..) => u.show | _ => t.show
  for p in d.formals do
    let some m := p.mode | continue
    let x := p.x
    let t := p.tl.lay
    if m.unique && m.borrow then
      out := out ++ [mk .annotBorrowedUnique x s!"parameter {nmOf x} of {dn} is both `@&` (the caller keeps its reference) and `unique` (the caller gives it up)"
        (.remove dn.toString (some (nmOf x)) "unique") (hint := "or remove `@&` if the body consumes it")]
    else if m.unique && valueTy x t then
      out := out ++ [mk .annotValueType x s!"parameter {nmOf x} of {dn} is `unique` but its type {tyName x t} is a value type (no reference)"
        (.remove dn.toString (some (nmOf x)) "unique") (hint := "values of this type are copied by value")]
    else if m.unique && p.borrowed then
      out := out ++ [mk .annotAbiBorrowed x s!"parameter {nmOf x} of {dn} is `unique` but the body never consumes it (Lean's ABI borrows it)"
        (.remove dn.toString (some (nmOf x)) "unique") (hint := "a read needs no uniqueness")]
  if d.rmode.unique && (!d.ret.lay.holds || d.ret.want matches some (.struct ..)) then
    out := out ++ [mk .annotValueType none s!"the result of {dn} is `unique` but its type {(match d.ret.want with | some u@(.struct ..) => u | _ => d.ret.lay).show} is a value type (no reference)"
      (.remove dn.toString none "unique (result)") (hint := "values of this type are copied by value")]
  let annotated := d.noAlloc || d.rmode.unique || d.rmode.comps.any id || d.formals.any fun p => p.mode.any fun m => m.unique || m.comps.any id
  let base := (d.madeAs .refined).getD d.name
  if annotated && !derived && !noinline base then
    out := out ++ [mk .annotNeedsNoinline none s!"{dn} carries `unique` or `@[no_alloc]` but is not `@[noinline]`: Lean may inline it and its demands would vanish"
      (.attribute dn.toString "@[noinline]")]
  return out

end Hpl.Unique
