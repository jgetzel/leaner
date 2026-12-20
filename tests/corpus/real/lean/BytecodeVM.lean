inductive Instr where
  | push (n : Int)
  | load (slot : Nat)
  | store (slot : Nat)
  | add | sub | mul | lt | eq
  | jmp (t : Nat)
  | jz (t : Nat)
  | print
  | halt
deriving Repr, Inhabited

inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | bin (op : String) (a b : Expr)
deriving Repr, Inhabited

inductive Stmt where
  | assign (x : String) (e : Expr)
  | while_ (c : Expr) (body : List Stmt)
  | if_ (c : Expr) (t e : List Stmt)
  | print (e : Expr)
deriving Repr, Inhabited

structure Compiler where
  code : Array Instr := #[]
  vars : List (String × Nat) := []

abbrev CM := StateM Compiler

def emit (i : Instr) : CM Nat := do
  let s ← get
  set { s with code := s.code.push i }
  return s.code.size

def slotOf (x : String) : CM Nat := do
  let s ← get
  match s.vars.lookup x with
  | some k => return k
  | none =>
    let k := s.vars.length
    set { s with vars := (x, k) :: s.vars }
    return k

def patch (at_ : Nat) (t : Nat) : CM Unit :=
  modify fun s => { s with code := s.code.modify at_ fun
    | .jmp _ => .jmp t
    | .jz _ => .jz t
    | i => i }

partial def compileExpr : Expr → CM Unit
  | .lit n => do let _ ← emit (.push n)
  | .var x => do let k ← slotOf x; let _ ← emit (.load k)
  | .bin op a b => do
    compileExpr a; compileExpr b
    let _ ← emit (match op with
      | "+" => .add | "-" => .sub | "*" => .mul | "<" => .lt | _ => .eq)

partial def compileStmt : Stmt → CM Unit
  | .assign x e => do compileExpr e; let k ← slotOf x; let _ ← emit (.store k)
  | .print e => do compileExpr e; let _ ← emit .print
  | .while_ c body => do
    let top := (← get).code.size
    compileExpr c
    let j ← emit (.jz 0)
    for s in body do compileStmt s
    let _ ← emit (.jmp top)
    patch j (← get).code.size
  | .if_ c t e => do
    compileExpr c
    let j ← emit (.jz 0)
    for s in t do compileStmt s
    let j2 ← emit (.jmp 0)
    patch j (← get).code.size
    for s in e do compileStmt s
    patch j2 (← get).code.size

def compile (prog : List Stmt) : Array Instr × Nat :=
  let prog' : CM Unit := do
    for s in prog do compileStmt s
    let _ ← emit .halt
  let ((), s) := prog'.run {}
  (s.code, s.vars.length)

structure VM where
  pc : Nat := 0
  stack : Array Int := #[]
  regs : Array Int
  out : Int := 0
  steps : Nat := 0

def VM.pop (vm : VM) : Int × VM :=
  let v := vm.stack.back!
  (v, { vm with stack := vm.stack.pop })

def run (code : Array Instr) (nregs : Nat) : VM := Id.run do
  let mut vm : VM := { regs := Array.replicate nregs 0 }
  let mut fuel := 400000000
  while fuel > 0 do
    fuel := fuel - 1
    vm := { vm with steps := vm.steps + 1 }
    let ins := code[vm.pc]!
    match ins with
    | .push n => vm := { vm with stack := vm.stack.push n, pc := vm.pc + 1 }
    | .load k => vm := { vm with stack := vm.stack.push vm.regs[k]!, pc := vm.pc + 1 }
    | .store k =>
      let (v, vm') := vm.pop
      vm := { vm' with regs := vm'.regs.set! k v, pc := vm'.pc + 1 }
    | .add | .sub | .mul | .lt | .eq =>
      let (b, vm1) := vm.pop
      let (a, vm2) := vm1.pop
      let r : Int := match ins with
        | .add => a + b | .sub => a - b | .mul => a * b
        | .lt => if a < b then 1 else 0
        | _ => if a == b then 1 else 0
      vm := { vm2 with stack := vm2.stack.push r, pc := vm2.pc + 1 }
    | .jmp t => vm := { vm with pc := t }
    | .jz t =>
      let (v, vm') := vm.pop
      vm := { vm' with pc := if v == 0 then t else vm'.pc + 1 }
    | .print =>
      let (v, vm') := vm.pop
      vm := { vm' with out := (vm'.out * 31 + v) % 1000000007, pc := vm'.pc + 1 }
    | .halt => break
  return vm

open Expr Stmt in
def sumProg (n : Int) : List Stmt :=
  [ assign "i" (lit 0), assign "s" (lit 0),
    while_ (bin "<" (var "i") (lit n))
      [ assign "s" (bin "+" (var "s") (bin "*" (var "i") (var "i"))),
        if_ (bin "<" (var "s") (lit 1000000)) [] [assign "s" (bin "-" (var "s") (lit 999983))],
        assign "i" (bin "+" (var "i") (lit 1)) ],
    print (var "s") ]

open Expr Stmt in
def fibProg (n : Int) : List Stmt :=
  [ assign "a" (lit 0), assign "b" (lit 1), assign "k" (lit 0),
    while_ (bin "<" (var "k") (lit n))
      [ assign "t" (bin "+" (var "a") (var "b")),
        if_ (bin "<" (var "t") (lit 1000000007)) [] [assign "t" (bin "-" (var "t") (lit 1000000007))],
        assign "a" (var "b"), assign "b" (var "t"),
        print (var "a"),
        assign "k" (bin "+" (var "k") (lit 1)) ] ]

open Expr Stmt in
def nestedProg (m : Int) : List Stmt :=
  [ assign "i" (lit 0), assign "c" (lit 0),
    while_ (bin "<" (var "i") (lit m))
      [ assign "j" (lit 0),
        while_ (bin "<" (var "j") (lit 40))
          [ if_ (bin "<" (bin "*" (var "j") (var "j")) (var "i")) [assign "c" (bin "+" (var "c") (lit 1))] [],
            assign "j" (bin "+" (var "j") (lit 1)) ],
        assign "i" (bin "+" (var "i") (lit 1)) ],
    print (var "c") ]

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 300000
  let t0 ← IO.monoNanosNow
  let mut h : Int := 7
  let mut steps := 0
  for p in [sumProg n, fibProg n, nestedProg (n / 20)] do
    let (code, nregs) := compile p
    let vm := run code nregs
    h := (h * 131 + vm.out + vm.regs.foldl (· + ·) 0) % 1000000007
    steps := steps + vm.steps
  let t1 ← IO.monoNanosNow
  IO.println s!"{h} {steps} {t1 - t0}"
  return 0
