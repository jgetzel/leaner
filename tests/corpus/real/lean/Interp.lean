import Std.Data.HashMap
open Std

inductive Tok where
  | num (n : Int) | id (s : String) | kw (s : String) | sym (s : String) | eof
deriving BEq, Repr, Inhabited

def keywords : List String := ["let", "if", "else", "while", "fn", "return", "print"]

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

partial def lexLoop (cs : Array Char) (i : Nat) (acc : Array Tok) : Except String (Array Tok) :=
  if h : i < cs.size then
    let c := cs[i]
    if c == ' ' || c == '\n' || c == '\t' then lexLoop cs (i + 1) acc
    else if c == '#' then
      let j := (List.range (cs.size - i)).find? (fun k => cs[i + k]? == some '\n') |>.getD (cs.size - i)
      lexLoop cs (i + j) acc
    else if c.isDigit then
      let j := (List.range (cs.size - i)).find? (fun k => !(cs[i + k]!).isDigit) |>.getD (cs.size - i)
      let n := (cs.extract i (i + j)).foldl (fun n d => n * 10 + (d.toNat - '0'.toNat)) 0
      lexLoop cs (i + j) (acc.push (.num n))
    else if isIdStart c then
      let j := (List.range (cs.size - i)).find? (fun k => !isIdChar (cs[i + k]!)) |>.getD (cs.size - i)
      let s := String.ofList (cs.extract i (i + j)).toList
      lexLoop cs (i + j) (acc.push (if keywords.contains s then .kw s else .id s))
    else
      let two := if i + 1 < cs.size then String.ofList [c, cs[i + 1]!] else ""
      if ["==", "!=", "<=", ">=", "&&", "||"].contains two then lexLoop cs (i + 2) (acc.push (.sym two))
      else if "+-*/%<>=(){}[];,!".contains c then lexLoop cs (i + 1) (acc.push (.sym (String.singleton c)))
      else .error s!"lex: unexpected '{c}' at {i}"
  else .ok (acc.push .eof)

def lex (s : String) : Except String (Array Tok) := lexLoop s.toList.toArray 0 #[]

inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | bin (op : String) (a b : Expr)
  | neg (a : Expr)
  | not (a : Expr)
  | call (f : String) (args : List Expr)
  | idx (a : Expr) (i : Expr)
  | arr (xs : List Expr)
deriving Inhabited

inductive Stmt where
  | let_ (x : String) (e : Expr)
  | set (x : String) (e : Expr)
  | setIdx (x : String) (i e : Expr)
  | if_ (c : Expr) (t e : List Stmt)
  | while_ (c : Expr) (body : List Stmt)
  | ret (e : Expr)
  | print (e : Expr)
  | expr (e : Expr)
deriving Inhabited

structure FnDef where
  params : List String
  body : List Stmt
deriving Inhabited

structure Prog where
  fns : List (String × FnDef)
  main : List Stmt

structure PS where
  toks : Array Tok
  i : Nat

abbrev Parse := StateT PS (Except String)

def peekT : Parse Tok := do let s ← get; return s.toks[s.i]?.getD .eof
def nextT : Parse Tok := do let t ← peekT; modify fun s => { s with i := s.i + 1 }; return t
def expectSym (c : String) : Parse Unit := do
  let t ← nextT
  if t != .sym c then throw s!"parse: expected '{c}', got {repr t}"
def expectId : Parse String := do
  match ← nextT with
  | .id s => return s
  | t => throw s!"parse: expected identifier, got {repr t}"

def prec : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" => 3 | "<" | ">" | "<=" | ">=" => 4
  | "+" | "-" => 5 | "*" | "/" | "%" => 6 | _ => 0

mutual
  partial def parseAtom : Parse Expr := do
    match ← nextT with
    | .num n => return .lit n
    | .sym "(" => let e ← parseExpr 1; expectSym ")"; return e
    | .sym "-" => return .neg (← parseAtom)
    | .sym "!" => return .not (← parseAtom)
    | .sym "[" => return .arr (← parseList "]")
    | .id x =>
      if (← peekT) == .sym "(" then
        let _ ← nextT
        return .call x (← parseList ")")
      else postfixIdx (.var x)
    | t => throw s!"parse: unexpected {repr t}"

  partial def postfixIdx (e : Expr) : Parse Expr := do
    if (← peekT) == .sym "[" then
      let _ ← nextT
      let i ← parseExpr 1
      expectSym "]"
      postfixIdx (.idx e i)
    else return e

  partial def parseList (close : String) : Parse (List Expr) := do
    if (← peekT) == .sym close then let _ ← nextT; return []
    let rec go (acc : List Expr) : Parse (List Expr) := do
      let e ← parseExpr 1
      match ← nextT with
      | .sym "," => go (e :: acc)
      | .sym c => if c == close then return (e :: acc).reverse else throw s!"parse: expected '{close}'"
      | _ => throw "parse: bad list"
    go []

  partial def parseExpr (minPrec : Nat) : Parse Expr := do
    let mut lhs ← parseAtom
    repeat
      match ← peekT with
      | .sym op =>
        let p := prec op
        if p == 0 || p < minPrec then break
        let _ ← nextT
        let rhs ← parseExpr (p + 1)
        lhs := .bin op lhs rhs
      | _ => break
    return lhs
end

mutual
  partial def parseBlock : Parse (List Stmt) := do
    expectSym "{"
    let rec go (acc : Array Stmt) : Parse (List Stmt) := do
      if (← peekT) == .sym "}" then let _ ← nextT; return acc.toList
      go (acc.push (← parseStmt))
    go #[]

  partial def parseStmt : Parse Stmt := do
    match ← peekT with
    | .kw "let" =>
      let _ ← nextT; let x ← expectId; expectSym "="; let e ← parseExpr 1; expectSym ";"; return .let_ x e
    | .kw "print" => let _ ← nextT; let e ← parseExpr 1; expectSym ";"; return .print e
    | .kw "return" => let _ ← nextT; let e ← parseExpr 1; expectSym ";"; return .ret e
    | .kw "while" => let _ ← nextT; let c ← parseExpr 1; return .while_ c (← parseBlock)
    | .kw "if" =>
      let _ ← nextT
      let c ← parseExpr 1
      let t ← parseBlock
      if (← peekT) == .kw "else" then
        let _ ← nextT
        let e ← if (← peekT) == .kw "if" then pure [← parseStmt] else parseBlock
        return .if_ c t e
      else return .if_ c t []
    | .id x =>
      let s ← get
      match s.toks[s.i + 1]? with
      | some (.sym "=") => let _ ← nextT; let _ ← nextT; let e ← parseExpr 1; expectSym ";"; return .set x e
      | some (.sym "[") =>
        let save ← get
        let _ ← nextT; let _ ← nextT
        let i ← parseExpr 1
        expectSym "]"
        if (← peekT) == .sym "=" then
          let _ ← nextT; let e ← parseExpr 1; expectSym ";"; return .setIdx x i e
        else
          set save; let e ← parseExpr 1; expectSym ";"; return .expr e
      | _ => let e ← parseExpr 1; expectSym ";"; return .expr e
    | _ => let e ← parseExpr 1; expectSym ";"; return .expr e
end

partial def parseProg : Parse Prog := do
  let mut fns := []
  let mut main := #[]
  repeat
    match ← peekT with
    | .eof => break
    | .kw "fn" =>
      let _ ← nextT
      let name ← expectId
      expectSym "("
      let mut ps := #[]
      if (← peekT) != .sym ")" then
        repeat
          ps := ps.push (← expectId)
          if (← peekT) == .sym "," then let _ ← nextT else break
      expectSym ")"
      fns := (name, ⟨ps.toList, ← parseBlock⟩) :: fns
    | _ => main := main.push (← parseStmt)
  return ⟨fns, main.toList⟩

inductive Val where
  | int (n : Int)
  | arr (xs : Array Val)
deriving Inhabited

structure Env where
  vars : HashMap String Val := {}

structure Machine where
  fns : HashMap String FnDef
  out : Array String := #[]
  steps : Nat := 0

abbrev Eval := StateT Machine (ExceptT String Id)

def Val.int! : Val → Eval Int
  | .int n => pure n
  | .arr _ => throw "type error: expected int"

def tick : Eval Unit := modify fun m => { m with steps := m.steps + 1 }

def binop (op : String) (a b : Int) : Eval Int :=
  match op with
  | "+" => pure (a + b) | "-" => pure (a - b) | "*" => pure (a * b)
  | "/" => if b == 0 then throw "division by zero" else pure (a / b)
  | "%" => if b == 0 then throw "division by zero" else pure (a % b)
  | "<" => pure (if a < b then 1 else 0) | ">" => pure (if a > b then 1 else 0)
  | "<=" => pure (if a ≤ b then 1 else 0) | ">=" => pure (if a ≥ b then 1 else 0)
  | "==" => pure (if a == b then 1 else 0) | "!=" => pure (if a != b then 1 else 0)
  | "&&" => pure (if a != 0 && b != 0 then 1 else 0) | "||" => pure (if a != 0 || b != 0 then 1 else 0)
  | _ => throw s!"unknown operator {op}"

inductive Flow where
  | next (env : HashMap String Val)
  | ret (v : Val)

mutual
  partial def eval (env : HashMap String Val) : Expr → Eval Val
    | .lit n => pure (.int n)
    | .var x => match env[x]? with
      | some v => pure v
      | none => throw s!"unbound variable {x}"
    | .neg a => do return .int (-(← (← eval env a).int!))
    | .not a => do return .int (if (← (← eval env a).int!) == 0 then 1 else 0)
    | .bin op a b => do
      tick
      let x ← (← eval env a).int!
      let y ← (← eval env b).int!
      return .int (← binop op x y)
    | .arr xs => do return .arr (← xs.toArray.mapM (eval env))
    | .idx a i => do
      match ← eval env a with
      | .arr xs =>
        let k ← (← eval env i).int!
        match xs[k.toNat]? with
        | some v => if k < 0 then throw "negative index" else pure v
        | none => throw s!"index {k} out of bounds"
      | _ => throw "type error: indexing an int"
    | .call "len" [a] => do
      match ← eval env a with
      | .arr xs => return .int xs.size
      | _ => throw "len of int"
    | .call f args => do
      tick
      let some fd := (← get).fns[f]? | throw s!"unknown function {f}"
      if fd.params.length != args.length then throw s!"arity mismatch calling {f}"
      let vals ← args.mapM (eval env)
      let env' := (fd.params.zip vals).foldl (fun e (p, v) => e.insert p v) ({} : HashMap String Val)
      match ← exec env' fd.body with
      | .ret v => return v
      | .next _ => return .int 0

  partial def exec (env : HashMap String Val) : List Stmt → Eval Flow
    | [] => pure (.next env)
    | s :: rest => do
      tick
      match s with
      | .let_ x e | .set x e => exec (env.insert x (← eval env e)) rest
      | .setIdx x i e =>
        let v ← eval env e
        let k := (← (← eval env i).int!).toNat
        match env[x]? with
        | some (.arr xs) =>
          if k < xs.size then exec (env.insert x (.arr (xs.set! k v))) rest else throw "index out of bounds"
        | _ => throw s!"{x} is not an array"
      | .print e =>
        let v ← eval env e
        let str := match v with
          | .int n => toString n
          | .arr xs => s!"array({xs.size})"
        modify fun m => { m with out := m.out.push str }
        exec env rest
      | .expr e => let _ ← eval env e; exec env rest
      | .ret e => return .ret (← eval env e)
      | .if_ c t f =>
        let b ← (← eval env c).int!
        match ← exec env (if b != 0 then t else f) with
        | .ret v => return .ret v
        | .next env' => exec (env'.fold (fun acc k v => if acc.contains k then acc.insert k v else acc) env) rest
      | .while_ c body =>
        let b ← (← eval env c).int!
        if b == 0 then exec env rest
        else
          match ← exec env body with
          | .ret v => return .ret v
          | .next env' =>
            let env := env'.fold (fun acc k v => if acc.contains k then acc.insert k v else acc) env
            exec env (s :: rest)
end

def run (src : String) : Except String (Array String × Nat) := do
  let toks ← lex src
  let (p, _) ← (parseProg.run ⟨toks, 0⟩)
  let fns := p.fns.foldl (fun m (k, f) => m.insert k f) ({} : HashMap String FnDef)
  match (exec {} p.main |>.run ⟨fns, #[], 0⟩ |>.run |> Id.run) with
  | .ok (_, m) => .ok (m.out, m.steps)
  | .error e => .error e

def sieve : String := "
fn sieve(n) {
  let marks = [];
  let i = 0;
  while i <= n { marks = marks; i = i + 1; }
  return n;
}
fn fib(n) { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }
fn collatz(n) {
  let steps = 0;
  while n != 1 {
    if n % 2 == 0 { n = n / 2; } else { n = 3 * n + 1; }
    steps = steps + 1;
  }
  return steps;
}
fn gcd(a, b) { while b != 0 { let t = a % b; a = b; b = t; } return a; }
fn sumsq(xs) {
  let i = 0; let s = 0;
  while i < len(xs) { s = s + xs[i] * xs[i]; i = i + 1; }
  return s;
}
fn bubble(xs) {
  let n = len(xs);
  let i = 0;
  while i < n {
    let j = 0;
    while j < n - 1 - i {
      if xs[j] > xs[j + 1] { let t = xs[j]; xs[j] = xs[j + 1]; xs[j + 1] = t; }
      j = j + 1;
    }
    i = i + 1;
  }
  return xs;
}
print fib(NFIB);
let c = 0; let m = 0; let k = 1;
while k <= NCOL { let s = collatz(k); if s > m { m = s; c = k; } k = k + 1; }
print c; print m;
print gcd(1071, 462);
let sorted = bubble([9, 3, 7, 1, 8, 2, 6, 5, 4, 0]);
print sumsq(sorted); print sorted[0]; print sorted[9];
let tot = 0; let q = 1;
while q <= NGCD { tot = tot + gcd(q * 7919, 104729 + q); q = q + 1; }
print tot;
"

def replaceAll (s a b : String) : String := s.replace a b

def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 1
  let src := ((sieve.replace "NFIB" (toString (14 + n))).replace "NCOL" (toString (300 * n))).replace "NGCD" (toString (1000 * n))
  match run src with
  | .error e => IO.println s!"error: {e}"; return 1
  | .ok (out, steps) =>
    for l in out do IO.println l
    IO.println s!"steps={steps}"
  for bad in ["print 1 / 0;", "print x;", "let a = [1]; print a[3];", "print (1;", "fn f(a) { return a; } print f(1, 2);", "print 1 $ 2;"] do
    match run bad with
    | .ok _ => IO.println "unexpected ok"
    | .error e => IO.println s!"error: {e}"
  return 0
