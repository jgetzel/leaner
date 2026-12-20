module

public import Hpl.Front.IRUtil
public import Hpl.Base.Fail

public section

namespace Hpl.Trmc

abbrev Shape := Option (Nat × Nat × Nat × Nat × Slot)

structure St where
  next : Nat
  cells : List (Var × Nat × Nat) := []
  like : List (Var × Option Var) := []
  bad : Bool := false

structure Made where
  entry : Decl
  loop : Decl
  sites : Nat
  pair : Bool

end Hpl.Trmc

namespace Hpl.Check.Facts
open Std

inductive LK where
  | nat | word | same

structure St where
  bits : Nat
  nat : HashMap Var Nat := {}
  word : HashMap Var Nat := {}
  cmp : HashMap Var (ArithOp × Var × Var × Bool) := {}
  lower : HashMap Var Nat := {}
  links : HashMap Var (List (Var × Int × LK)) := {}
  ty : HashMap Var Ty := {}

abbrev Args := List (Option Nat × Option Nat)

structure R where
  viol : List String := []
  calls : List (Lean.Name × Args) := []

end Hpl.Check.Facts

namespace Hpl.Unbox
open Std

inductive Dir where
  | box
  | unbox
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

def Dir.text : Dir → String
  | .box => "box"
  | .unbox => "unbox"

structure Peer where
  text : String
  fn : Option Lean.Name := none

structure Crossing where
  site : Var
  dir : Dir
  text : String
  peer : Option Lean.Name
  refuses : Bool

inductive Origin where
  | body (loop : Bool)
  | leanCopy
  | wrapper
  | closureEntry
  | flatEntry
  | global
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

def Origin.forLean : Origin → Bool
  | .leanCopy | .wrapper | .global => true
  | .body _ | .closureEntry | .flatEntry => false

def Origin.suffix : Origin → String
  | .body true => ", inside a loop: O(n) per iteration"
  | .body false => ""
  | .leanCopy => " (copy in Lean's layout for Lean's callers)"
  | .wrapper => " (wrapper for Lean's callers)"
  | .closureEntry => " (closure entry)"
  | .flatEntry => " (flat entry)"
  | .global => " (global in Lean's ABI)"

inductive Reason where
  | conv (c : Crossing) (o : Origin)
  | unboxedConv (ty : String) (cLayout : Bool) (text : String)

def unboxedMark (cLayout : Bool) : String := if cLayout then "@[c_layout] (so @[unboxed])" else "@[unboxed]"

def Reason.render : Reason → String
  | .conv c o => c.text ++ o.suffix
  | .unboxedConv u cl t => s!"`{u}` is {unboxedMark cl}: {t}"

def Reason.unboxed? : Reason → Option (DiagId × String × Bool)
  | .unboxedConv u cl _ => some (.unboxedConvert, u, cl)
  | .conv .. => none

inductive Note.Kind where
  | conv (dir : Dir) (origin : Origin)
  | layout
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

def Reason.kind : Reason → Note.Kind
  | .conv c o => .conv c.dir o
  | .unboxedConv .. => .layout

structure Note where
  decl : Lean.Name
  site : Var
  msg : String
  kind : Note.Kind := .layout
  siteId : Option String := none
  pos : String := ""
  deriving Repr, Inhabited

structure Remark where
  decl : Lean.Name
  site : Var
  reason : Reason

def Remark.note (r : Remark) : Note := { decl := r.decl, site := r.site, msg := r.reason.render, kind := r.reason.kind }

def lostText (ls : List Remark) : String :=
  let lines := ls.map fun n => s!"leaner: error[layout.lost] {n.decl}: x_{n.site}: {n.reason.render}"
  s!"{"\n".intercalate lines}\nhpl: {ls.length} function(s) lost the flat array layout (--strict-layout); fix the first, `{(ls.head?.map (·.decl)).getD .anonymous}`: keep its array out of the conversion its record names (leaner FILE --explain names x_N); nothing written"

inductive Error where
  | cannot (fn : Lean.Name) (why : String) (internal : Bool)
  | lost (ls : List Remark)
  | check (s : String)
  | other (s : String)

def Error.text : Error → String
  | .cannot fn why internal => s!"leaner: cannot compile `{fn}`: {if internal then "internal: " else ""}{why}"
  | .lost ls => lostText ls
  | .check s => s
  | .other s => s

def Error.fail? : Error → Option Fail
  | .cannot fn why internal => some (.cannot (toString fn) s!"{if internal then "internal: " else ""}{why}")
  | .lost _ | .check _ | .other _ => none

structure Ctx where
  decl : Lean.Name
  sigs : HashMap Lean.Name (List Ty × Ty)
  workers : HashMap Lean.Name Lean.Name
  exts : HashMap Lean.Name ExtFn
  ret : Ty
  word : Nat
  adts : HashMap Ty.Key AdtInfo := {}
  shaped : Std.HashSet Ty.Key := {}
  params : List Var := []
  cloEntries : HashMap (Lean.Name × Nat) (Lean.Name × List Ty) := {}
  guardEntry : Lean.Name → Nat → Option (Lean.Name × Lean.Name × Nat) := fun _ _ => none
  refined : Std.HashSet Lean.Name := {}
  onces : Std.HashSet Lean.Name := {}
  jps : HashMap JoinId (List (Var × Place.TL)) := {}
  datas : Ty.Datas := {}
  keys : Lean.Name → Option ((List Ty.Lean × Ty.Lean) × List Nat) := fun _ => none
  result : Option Ty.Lean := none
  protectedLayout : Ty → Bool := fun _ => false
  sites : Boundary.Sigs := {}
  want : Ty.Lean → Option Ty := fun _ => none
  self : Lean.Name := .anonymous
  nested : Bool := false

structure St where
  next : Nat
  tys : HashMap Var Ty := {}
  keys : HashMap Var Ty.Lean := {}
  defs : HashMap Var Expr := {}
  ren : HashMap Var Operand := {}
  hints : HashMap Var Ty := {}
  pre : Array (Var × Place.TL × Expr) := #[]
  passed : HashMap Var (List Ty) := {}
  ctorOf : HashMap Var Nat := {}
  fieldSites : HashMap Var Boundary.Site := {}
  passedFn : Array (Lean.Name × Nat × Option Ty) := #[]
  fwdFn : Array (Lean.Name × Nat × Lean.Name × Nat) := #[]
  argTys : Array (Lean.Name × Nat × Var × Ty) := #[]
  logs : Array (Var × Ty) := #[]
  made : Std.HashSet Var := {}
  realized : Bool := false

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

abbrev M := ReaderT Ctx (StateT St (Except Error))

end Hpl.Unbox

namespace Hpl.Narrow

inductive Entry where
  | rel (p k j : Nat)
  | lower (p m : Nat)
  | le (p j : Nat)
  | col (p k : Nat)
  | gseed (p b : Nat)
  | gload (x b : Nat)
  deriving BEq, Repr, Inhabited, Hashable, Ord

end Hpl.Narrow

namespace Hpl.Fields

structure Want where
  slot : Slot
  read : Place.TL
  unbox : Option Ty := none
  fresh : Bool := true
  held : Bool := true
  hint : Option Ty := none
  nest : Bool := false
  struct : Bool := false
  keep : Bool := true

end Hpl.Fields

namespace Hpl.ArgProj

abbrev Copies := Std.HashMap Lean.Name (Lean.Name × List (Nat × List Fields.Want))

end Hpl.ArgProj

namespace Hpl.Closure

inductive Reason where
  | arity (arity fixed applied : Nat)
  | notCompiled
  | unknown
  | candidates (total limit : Nat)
  | partialFlow (dropped total limit : Nat)

inductive Outcome where
  | kept (callee : Option Lean.Name) (reason : Reason)
  | direct (callee : Lean.Name) (arity : Nat)
  | guarded (callee : Lean.Name) (fixed applied : Nat)
  | flat (sig args : Nat)

inductive Event where
  | fuelOut
  | site (caller : Lean.Name) (x : Var) (outcome : Outcome)

end Hpl.Closure

namespace Hpl.CallPat

inductive Reason where
  | annotated
  | depth (limit : Nat)
  | copies (limit : Nat)

inductive Outcome where
  | kept (reason : Reason)
  | specialised (copy : Lean.Name)

structure Event where
  caller : Lean.Name
  x : Var
  callee : Lean.Name
  outcome : Outcome
  pattern : String

end Hpl.CallPat

namespace Hpl.Take

inductive Event where
  | shadowed (fn : Lean.Name)
  | kept (fn : Lean.Name) (x src : Var) (why : String)
  | taken (fn : Lean.Name) (x src : Var) (jps reads : Nat)

end Hpl.Take

namespace Hpl.Import

inductive LateEvent where
  | sent (caller callee : Lean.Name) (count : Nat) (copy : Lean.Name)
  | kept (caller callee : Lean.Name) (count : Nat) (why : String)

end Hpl.Import

namespace Hpl.Inline

inductive Event where
  | kept (caller callee : Lean.Name) (why : String)
  | inlined (caller callee : Lean.Name) (size : Nat)
  | fuelOut (caller : Lean.Name)
  | grown (cut callee : Lean.Name) (size limit : Nat) (loop : Bool)

end Hpl.Inline

namespace Hpl.ArgProj

inductive Event where
  | fieldUnread (caller : Lean.Name) (x : Var) (callee : Lean.Name)
  | projected (caller : Lean.Name) (x : Var) (callee copy : Lean.Name) (reads : Nat)

end Hpl.ArgProj

namespace Hpl.Late

inductive Reason where
  | notBlind (why : String)
  | definesArgument (x : Var)
  | containerUsed (x : Var)
  | printOrder (x : Var) (why : String)
  | notCertain (x : Var)

inductive Event where
  | kept (caller walk : Lean.Name) (reason : Reason)
  | split (caller walk : Lean.Name) (consumed : Var)

end Hpl.Late

namespace Hpl.Version

inductive Reason where
  | noNat
  | noBound
  | noGain (hoisted before after : Nat)
  | missingSize (fn : Lean.Name)

inductive Event where
  | unpacked (fn : Lean.Name) (xs : List Var) (copy : Lean.Name)
  | escapes (fn : Lean.Name) (x : Var)
  | versioned (fn : Lean.Name) (detail : String)
  | kept (fn : Lean.Name) (reason : Reason)

def Event.rename (r : Lean.Name → Lean.Name) : Event → Event
  | .unpacked f xs g => .unpacked (r f) xs (r g)
  | .escapes f x => .escapes (r f) x
  | .versioned f d => .versioned (r f) d
  | .kept f (.missingSize g) => .kept (r f) (.missingSize (r g))
  | .kept f w => .kept (r f) w

end Hpl.Version

namespace Hpl.RefCell

inductive Reason where
  | conflict (a b : Ty)
  | noCell (x : Var) (ty : Ty)
  | noType (x : Var)
  | stored
  | prim (f : Lean.Name)
  | ctor
  | closure
  | read
  | operation (op : String)
  | jump
  | returned
  | counted
  | matched
  | annotated (fn : Lean.Name)
  | passed (fn : Lean.Name)

inductive Event where
  | fuelOut
  | call (fn : Lean.Name) (x : Var) (callee copy : Lean.Name)
  | localCell (fn : Lean.Name) (x : Var) (ty : Ty)
  | kept (fn : Lean.Name) (x : Var) (reason : Reason)

def Event.rename (r : Lean.Name → Lean.Name) : Event → Event
  | .fuelOut => .fuelOut
  | .call f x g c => .call (r f) x (r g) (r c)
  | .localCell f x t => .localCell (r f) x t
  | .kept f x w => .kept (r f) x (match w with
    | .prim g => .prim (r g)
    | .annotated g => .annotated (r g)
    | .passed g => .passed (r g)
    | _ => w)

structure Report where
  events : Array Event := #[]
  undone : Bool := false

end Hpl.RefCell

namespace Hpl.Hoist

inductive CounterEvent where
  | cloneCall (fn : Lean.Name)
  | narrowed (fn : Lean.Name) (x : Var)
  | join (fn : Lean.Name) (x : Var) (jp : JoinId)
  | seeded (fn : Lean.Name) (x : Var)

inductive Reason where
  | built (x : Var)
  | passed (x : Var) (callee : String) (twice : Bool)
  | selfCall (i : Nat)
  | arrayOp (x : Var) (op : AOp)
  | ctor (x : Var)
  | join (p x : Var)
  | cases (x : Var)
  | counted (x : Var)
  | stray (op : Lean.Name)
  | dispatcher (x : Var)

def Reason.text : Reason → String
  | .built x => s!"x_{x} built and kept"
  | .passed x g twice => s!"x_{x} passed {if twice then "twice " else ""}to {g}"
  | .selfCall i => s!"self call does not pass the chain at position {i}"
  | .arrayOp x op => s!"x_{x} passed to the array operation {repr op}"
  | .ctor x => s!"x_{x} used by a constructor or projection"
  | .join p x => s!"join point parameter x_{p} receives x_{x}, not the chain"
  | .cases x => s!"cases on x_{x}"
  | .counted x => s!"RC adds a reference to x_{x} (a second use)"
  | .stray op => s!"unchecked write by {op} outside the chains"
  | .dispatcher x => s!"the dispatcher adds a reference to x_{x}"

inductive UniqueEvent where
  | kept (fn : Lean.Name) (x : Var) (reason : Reason)
  | hoisted (fn : Lean.Name) (x : Var)
  | reserve (fn : Lean.Name) (x : Var) (pushes : Nat) (bound : Var)

end Hpl.Hoist
