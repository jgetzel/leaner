module

public import Gear.Fresh
import Std.Data.HashSet.Lemmas
public import Hpl.Front.IR.Decl
import Hpl.Front.ExprView
import Hpl.Front.IR.Names

public section

namespace Hpl.Fresh
open Gear.Fresh

open Lean

def hplLike : Name → Bool
  | .str p s => s.startsWith "_hpl" || hplLike p
  | .num p _ => hplLike p
  | .anonymous => false

@[inline] def named {α β γ} (used : Std.HashSet Name) (xs : List α) (make : α → Option (Decl × β))
    (emit : α → Decl → β → γ) : List γ × Std.HashSet Name :=
  let (rev, used) := xs.foldl (init := ([], used)) fun (acc, u) x =>
    match make x with
    | some (d, payload) =>
      let (n, u) := take u d.name
      (emit x { d with name := n } payload :: acc, u)
    | none => (acc, u)
  (rev.reverse, used)

def codeNames (c : Code) : List Name := c.collect fun
  | .let _ _ _ e _ => e.refs.map (·.2)
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => []

def used (p : Program) : Std.HashSet Name :=
  let s := p.taken.foldl (fun s n => s.insert n) {}
  let s := p.decls.foldl (fun s d => (codeNames d.body).foldl (fun s n => s.insert n) (s.insert d.name)) s
  p.exts.foldl (fun s e => s.insert e.name) s

def firstDup {α} [BEq α] [Hashable α] (seen : Std.HashSet α) : List α → Option α
  | [] => none
  | a :: l => if seen.contains a then some a else firstDup (seen.insert a) l

def paramClash (p : Program) : Option String :=
  p.decls.findSome? fun d => (firstDup {} (d.params.map (·.1))).map fun x => s!"`{d.name}` has two parameters x_{x}"

abbrev MadeMap := Std.HashMap Name (List (Name × Made))

def _root_.Hpl.Decl.madeAs (d : Decl) (tag : Made) : Option Name :=
  match d.made with
  | (b, t) :: _ => if t == tag then some b else none
  | [] => none

def _root_.Hpl.Decl.madeWith (d : Decl) (tag : Made) : Bool := d.made.any (·.2 == tag)

def _root_.Hpl.Program.libraryCopies (p : Program) : NameSet :=
  let roots := NameSet.ofList p.libraryRoots
  p.decls.foldl (init := {}) fun copies d =>
    if d.internal && (roots.contains d.origin || d.madeWith .lib) then copies.insert d.name else copies

def _root_.Hpl.Decl.isSlow (d : Decl) : Bool := d.madeWith .slow

def _root_.Hpl.Decl.flatOf? (d : Decl) : Option (Name × Nat) :=
  match d.made with
  | (t, .flat k) :: _ => some (t, k)
  | _ => none

def _root_.Hpl.Decl.cloOf? (d : Decl) : Option (Name × Nat) :=
  match d.made with
  | (g, .clo k) :: _ => some (g, k)
  | _ => none

def _root_.Hpl.Decl.refinedEntry (d : Decl) : Bool := (d.madeAs .refined).isSome || (d.madeAs .lib).isSome || d.internal

def _root_.Hpl.voidSlots {α : Type} (vs : List Nat) (n : Nat) (xs : List α) : List (Option α) :=
  ((List.range n).foldl (fun (acc, r) j => if vs.contains j then (acc ++ [none], r) else (acc ++ [r.head?], r.drop 1)) (([] : List (Option α)), xs)).1

def byBase (ds : List Decl) : Std.HashMap (Name × Made) Name :=
  ds.foldl (fun m d => match d.made with | k :: _ => m.insert k d.name | [] => m) {}

def madeOf (ds : List Decl) : MadeMap :=
  ds.foldl (fun m d => if d.made.isEmpty then m else m.insert d.name d.made) {}

def madeKey (d : Decl) : Name × List Made :=
  (d.origin, d.made.map (·.2))

def versionedOf (ds : List Decl) (tag : Made) : Std.HashMap Name Name :=
  let byKey : Std.HashMap (Name × List Made) (Option Name) :=
    ds.foldl (fun m d => let k := madeKey d; m.insert k (if m.contains k then none else some d.name)) {}
  ds.foldl (init := {}) fun m d =>
    match d.made.findIdx? (·.2 == tag) with
    | some i =>
      let (r, ts) := madeKey d
      match byKey[(r, ts.eraseIdx i)]? with
      | some (some b) => m.insert d.name b
      | _ => m
    | none => m

def isSlowIn (m : MadeMap) (n : Name) : Bool := (m.getD n []).any (·.2 == .slow)

def asOf (m : MadeMap) (n : Name) (tag : Made) : Option Name :=
  match m[n]? with
  | some ((b, t) :: _) => if t == tag then some b else none
  | _ => none

private def renConv (r : Name → Name) : Expr → Expr
  | .conv c x => .conv (c.mapNames r) x
  | e => catchall% e

def renRefs (r : Name → Name) (d : Decl) (prims := false) : Decl :=
  let rename (e : Expr) := renConv r (e.mapNames fun role n => if !prims && role matches .prim then n else r n)
  let body := d.body.map {
    bind := fun x t ct e k =>
      .let x t (ct && !prims) (rename e) k
    jp := fun j ps ct b k => .jp j ps ct b k }
  { d with body, writes := d.writes.mapExpr (fun _ => rename), baked := d.baked.map (·.mapClosures r) }

private def renDecl (r : Name → Name) (prims : Bool) (d : Decl) : Decl :=
  { renRefs r d prims with name := r d.name, made := d.made.map fun (b, t) => (r b, t) }

private def renProgram (r : Name → Name) (p : Program) : Program :=
  { p.withDecls (p.decls.map (renDecl r false)) with
    callbacks := p.callbacks.map fun cb => { cb with fn := r cb.fn },
    libraryRoots := p.libraryRoots.map r, entry? := p.entry?.map r }

private def unhideIn (back : Std.HashMap Name Name) : Name → Name
  | .anonymous => back[Name.anonymous]?.getD .anonymous
  | n@(.str q s) => back[n]?.getD (.str (unhideIn back q) s)
  | n@(.num q i) => back[n]?.getD (.num (unhideIn back q) i)

def around {α} (p : Program) (pass : (Name → Name) → Program → Program × α) (ren : (Name → Name) → α → α) : Program × α :=
  let src := (p.taken.filter hplLike).eraseDups
  if src.isEmpty then pass id p else
  let (hide, back, u) := src.foldl (fun (h, b, u) k =>
    let x := pick u `hplHidden
    (h.insert k x, b.insert x k, u.insert x)) (({} : Std.HashMap Name Name), ({} : Std.HashMap Name Name), used p)
  let unhide := unhideIn back
  let (q, a) := pass unhide (renProgram (fun n => hide.getD n n) p)
  let old : Std.HashSet Name := p.decls.foldl (fun s d => s.insert (hide.getD d.name d.name)) {}
  let (moved, _) := q.decls.foldl (fun (m, u) d =>
    let n := unhide d.name
    if !old.contains d.name && hide.contains n then let n' := pick u n; (m.insert d.name n', u.insert n') else (m, u))
    (({} : Std.HashMap Name Name), q.decls.foldl (fun u d => u.insert (unhide d.name)) u)
  let r (n : Name) : Name := match moved[n]? with | some n' => n' | none => unhide n
  (renProgram r q, ren r a)

def rootStr : Name → Option String
  | .str .anonymous s => some s
  | .str p _ | .num p _ => rootStr p
  | .anonymous => none

private def reroot (r : String) : Name → Name
  | .str .anonymous _ => .str .anonymous r
  | .str p s => .str (reroot r p) s
  | .num p i => .num (reroot r p) i
  | .anonymous => .anonymous

structure Hide where
  fwd : Std.HashMap String String := {}
  back : Std.HashMap String String := {}
  src : Std.HashSet Name := {}
  deriving Inhabited

def Hide.isEmpty (h : Hide) : Bool := h.fwd.isEmpty

private def Hide.ofSrc (h : Hide) : Name → Bool
  | .anonymous => false
  | n@(.str p _) | n@(.num p _) => h.src.contains n || h.ofSrc p

def Hide.name (h : Hide) (n : Name) : Name :=
  if h.isEmpty || !h.ofSrc n || (!h.src.contains n && (spineCopy? n).isSome) then n else
  match rootStr n >>= (h.fwd[·]?) with
  | some r => reroot r n
  | none => n

def Hide.unname (h : Hide) (n : Name) : Name :=
  match rootStr n >>= (h.back[·]?) with
  | some o => reroot o n
  | none => n

def Hide.hidden (h : Hide) (n : Name) : Bool := (rootStr n).any h.back.contains

def Hide.str (h : Hide) (s : String) : String :=
  h.back.fold (fun s p o => s.replace p o) s

def Hide.of (src : List Name) (names : Name → Bool) (used : List Name) : Hide := Id.run do
  let src := src.filter fun n => (rootStr n).any (·.startsWith "_hpl") && names n
  let roots := (src.filterMap rootStr).eraseDups
  let taken : List String := (used.filterMap rootStr).eraseDups
  let free (c : String) : Bool := !taken.any (·.startsWith c)
  let mut h : Hide := { src := src.foldl (·.insert ·) {} }
  let mut k := 1
  for r in roots do
    for _ in [0:taken.length] do
      if free s!"hplSrc{k}_" then break
      k := k + 1
    h := { h with fwd := h.fwd.insert r s!"hplSrc{k}_", back := h.back.insert s!"hplSrc{k}_" r }
    k := k + 1
  return h

def renAll (r : Name → Name) (p : Program) : Program :=
  { (p.mapDecls (renDecl r true)).withExts (p.exts.map fun x => { x with name := r x.name }) with
    callbacks := p.callbacks.map fun cb => { cb with fn := r cb.fn },
    taken := p.taken.map r, libraryRoots := p.libraryRoots.map r, entry? := p.entry?.map r }

def Hide.restore (h : Hide) (p : Program) : Program := Id.run do
  if h.isEmpty then return p
  let names := p.decls.foldl (fun s d => d.made.foldl (·.insert ·.1) s) (p.callbacks.foldl (·.insert ·.fn) (used p))
  let back : Std.HashSet Name := names.fold (fun s n => if h.hidden n then s.insert (h.unname n) else s) {}
  let mut all : Std.HashSet Name := names.fold (fun s n => s.insert (h.unname n)) {}
  let mut moved : Std.HashMap Name Name := {}
  for n in names.toList do
    if !h.hidden n && back.contains n then
      let n' := pick all n
      moved := moved.insert n n'
      all := all.insert n'
  let r (n : Name) : Name := if h.hidden n then h.unname n else moved.getD n n
  let q := renAll r p
  return { q with extAs := p.exts.filterMap fun e => if r e.name != e.name then some (r e.name, e.name) else none }

end Hpl.Fresh
