import Leaner.Annot.Expect
import Std.Data.HashMap

inductive Val where
  | ref (a : Nat)
  | box (n : Nat)
  deriving Inhabited

inductive Obj where
  | ctor (tag : Nat) (objs : Array Val)
  | clo (fn : Nat) (arity : Nat) (args : Array Val)
  deriving Inhabited

structure Cell where
  obj : Obj
  rc : Nat := 1
  persistent : Bool := false
  freed : Bool := false
  deriving Inhabited

inductive Err where
  | fuel
  | bug (what : String)
  deriving Inhabited

structure St where
  heap : Array Cell := #[]
  steps : Nat := 1000000
  panics : Array String := #[]
  out : String := ""
  consts : Std.HashMap String Val := {}
  strided : Std.HashSet String := {}
  sums : Std.HashSet String := {}
  caps : Nat → Nat := fun _ => 0
  words : Std.HashMap UInt64 UInt64 := {}
  codes : Array String := #[]
  deriving Inhabited

abbrev M := StateT St (Except Err)

def bug (s : String) : M α := throw (.bug s)

def alloc (o : Obj) : M Val := do
  if (← get).steps < 1 then throw .fuel
  modifyGet fun st => (.ref st.heap.size, { st with steps := st.steps - 1, heap := st.heap.push { obj := o } })

def cell (a : Nat) : M Cell := do
  let some c := (← get).heap[a]? | bug s!"dangling #{a}"
  if c.freed then bug s!"released #{a}"
  return c

def getObj : Val → M Obj
  | .ref a => return (← cell a).obj
  | .box n => bug s!"object expected, got {n}"

def exclusive (a : Nat) : M Bool := do
  let c ← cell a
  return c.rc == 1 && !c.persistent

def decVal : Val → M Unit
  | .ref a => do
    let c ← cell a
    if c.rc > 1 then modify fun st => { st with heap := st.heap.set! a { c with rc := c.rc - 1 } }
    else modify fun st => { st with heap := st.heap.set! a { c with rc := 0, freed := true } }
  | .box _ => pure ()

def incVal : Val → M Unit
  | .ref a => do
    let c ← cell a
    modify fun st => { st with heap := st.heap.set! a { c with rc := c.rc + 1 } }
  | .box _ => pure ()

inductive Expr where
  | lit (n : Nat)
  | lam (fn arity : Nat)
  | app (f : Expr) (args : List Expr)
  | word (k : Nat) (e : Expr)
  deriving Inhabited

mutual
def apply (fuel : Nat) (counted : Bool) (f : Val) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  let .ref a := f | bug "not a closure"
  let .clo fn arity fixed ← getObj f | bug "not a closure"
  if counted then
    if ← exclusive a then modify fun st => { st with heap := st.heap.set! a { st.heap[a]! with freed := true } }
    else
      for x in fixed do incVal x
      decVal f
  let all := fixed.toList ++ args
  if all.length < arity then return ← alloc (.clo fn arity all.toArray)
  let r ← call fuel fn (all.take arity)
  if all.length == arity then return r
  apply fuel counted r (all.drop arity)

def call (fuel : Nat) (fn : Nat) (args : List Val) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  modify fun st => { st with words := st.words.insert fn.toUInt64 args.length.toUInt64 }
  match args with
  | [] => return .box fn
  | a :: _ => if fn % 3 == 0 then return a else expr fuel (.lit (fn + args.length))

def expr (fuel : Nat) (e : Expr) : M Val := do
  match fuel with
  | 0 => throw .fuel
  | fuel + 1 =>
  match e with
  | .lit n => return .box n
  | .lam fn arity => alloc (.clo fn arity #[])
  | .app f args =>
    let fv ← expr fuel f
    let avs ← args.mapM (expr fuel)
    apply fuel (fuel % 2 == 0) fv avs
  | .word k e =>
    let v ← expr fuel e
    modify fun st => { st with words := st.words.insert k.toUInt64 (k * 2).toUInt64 }
    return v
end

def prog (n : Nat) : Expr :=
  (List.range n).foldl (fun e i => .app (.lam (i + 1) (3 + i % 2)) [.word i e, .lit i, .app (.lam (i + 2) 1) [.lit 7]]) (.lit 0)

@[expect run, flags "-T" "check-own"]
def main (args : List String) : IO UInt32 := do
  match (expr 1000 (prog (12 + args.length))).run {} with
  | .ok (r, st) =>
    let rv := match r with | .ref a => a | .box n => n + 100000
    IO.println s!"{rv} {st.heap.size} {st.words.size} {st.words.toList.map (fun (k, v) => k + v) |>.foldl (· + ·) 0} {(st.heap.map (·.rc)).toList} {(st.heap.map (·.freed)).toList}"
  | .error (.bug e) => IO.println e
  | .error .fuel => IO.println "fuel"
  return 0
