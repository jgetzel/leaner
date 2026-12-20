module

public section

namespace Gear.Text

structure Err where
  pos : Nat
  want : String
  deriving Inhabited

@[expose] def Dec (α : Type) : Type := ByteArray → Nat → Except Err (α × Nat)

namespace Dec

@[inline] protected def pure {α : Type} (x : α) : Dec α := fun _ i => .ok (x, i)

@[inline] protected def bind {α β : Type} (d : Dec α) (f : α → Dec β) : Dec β := fun b i =>
  match d b i with
  | .ok (x, j) => f x b j
  | .error e => .error e

instance : Monad Dec where
  pure := Dec.pure
  bind := Dec.bind

@[inline] def fail {α : Type} (want : String) : Dec α := fun _ i => .error ⟨i, want⟩

end Dec

class Text (α : Type) where
  put : α → String → String
  get : Nat → Dec α

@[inline] def seq (p q : String → String) : String → String := fun s => q (p s)

@[inline] def lit (t : String) : String → String := fun s => s ++ t

@[inline] def text {α : Type} [Text α] (a : α) : String := Text.put a ""

@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

def isSpace (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

def isIdent (c : UInt8) : Bool :=
  isDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c == 39 || c == 33 || c == 63 || 128 ≤ c

def isIdentStart (c : UInt8) : Bool := isIdent c && !isDigit c

def spanGo (p : UInt8 → Bool) (b : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => if i < b.size && p (byteAt b i) then spanGo p b k (i + 1) else i

@[inline] def span (p : UInt8 → Bool) (b : ByteArray) (i : Nat) : Nat := spanGo p b (b.size - i) i

@[inline] def skip (b : ByteArray) (i : Nat) : Nat := span isSpace b i

def ws : Dec Unit := fun b i => .ok ((), skip b i)

def at? (b : ByteArray) (i : Nat) (t : String) : Bool :=
  let u := t.toUTF8
  i + u.size ≤ b.size && (b.extract i (i + u.size)).data == u.data

def sym (t : String) : Dec Unit := fun b i =>
  let i := skip b i
  if at? b i t then .ok ((), i + t.utf8ByteSize) else .error ⟨i, s!"'{t}'"⟩

def peek (t : String) : Dec Bool := fun b i => .ok (at? b (skip b i) t, i)

def try? (t : String) : Dec Bool := fun b i =>
  let j := skip b i
  if at? b j t then .ok (true, j + t.utf8ByteSize) else .ok (false, i)

def peekByte : Dec UInt8 := fun b i => .ok (byteAt b (skip b i), i)

def fuel : Dec Nat := fun b i => .ok (b.size - i + 1, i)

def atEnd : Dec Bool := fun b i => .ok (skip b i ≥ b.size, i)

def slice (b : ByteArray) (i j : Nat) (want : String) : Except Err String :=
  match String.fromUTF8? (b.extract i j) with
  | some s => .ok s
  | none => .error ⟨i, want⟩

def ident : Dec String := fun b i =>
  let i := skip b i
  let j := span isIdent b i
  if j == i || isDigit (byteAt b i) then .error ⟨i, "a name"⟩ else (slice b i j "a name").map (·, j)

def nat : Dec Nat := fun b i =>
  let i := skip b i
  let j := span isDigit b i
  if j == i then .error ⟨i, "a number"⟩
  else .ok ((List.range (j - i)).foldl (fun n k => 10 * n + (byteAt b (i + k) - 48).toNat) 0, j)

def int : Dec Int := do
  if ← try? "-" then return Int.negSucc ((← nat) - 1) else return Int.ofNat (← nat)

def head : Dec (Bool × String) := do
  if ← try? "(" then return (true, ← ident) else return (false, ← ident)

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def hex2 (n : Nat) : String := ("".push (hexDigit (n / 16 % 16))).push (hexDigit (n % 16))

def quote (s : String) : String :=
  s.foldl (fun acc c => match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\t' => acc ++ "\\t"
    | '\r' => acc ++ "\\r"
    | c => if c.toNat < 32 || c.toNat == 127 then acc ++ "\\x" ++ hex2 c.toNat else acc.push c) "\"" ++ "\""

def unhex (c : UInt8) : Option Nat :=
  if isDigit c then some (c - 48).toNat
  else if 97 ≤ c && c ≤ 102 then some (c - 87).toNat
  else none

def strGo (b : ByteArray) : Nat → Nat → ByteArray → Except Err (ByteArray × Nat)
  | 0, i, _ => .error ⟨i, "a closing '\"'"⟩
  | k + 1, i, acc =>
    if i ≥ b.size then .error ⟨i, "a closing '\"'"⟩ else
    let c := byteAt b i
    if c == 34 then .ok (acc, i + 1)
    else if c == 92 then
      match byteAt b (i + 1) with
      | 110 => strGo b k (i + 2) (acc.push 10)
      | 116 => strGo b k (i + 2) (acc.push 9)
      | 114 => strGo b k (i + 2) (acc.push 13)
      | 34 => strGo b k (i + 2) (acc.push 34)
      | 92 => strGo b k (i + 2) (acc.push 92)
      | 120 =>
        match unhex (byteAt b (i + 2)), unhex (byteAt b (i + 3)) with
        | some h, some l => strGo b k (i + 4) (acc.push (16 * h + l).toUInt8)
        | _, _ => .error ⟨i, "two hex digits after \\x"⟩
      | _ => .error ⟨i, "an escape \\n \\t \\r \\\" \\\\ or \\xHH"⟩
    else strGo b k (i + 1) (acc.push c)

def str : Dec String := fun b i =>
  let i := skip b i
  if byteAt b i != 34 then .error ⟨i, "a string"⟩ else
  match strGo b (b.size - i) (i + 1) .empty with
  | .ok (bs, j) => (slice bs 0 bs.size "UTF-8 text").map (·, j) |>.mapError fun _ => ⟨i, "UTF-8 text"⟩
  | .error e => .error e

def sepGo {α : Type} (g : Dec α) (close : String) : Nat → List α → Dec (List α)
  | 0, _ => Dec.fail "less nesting"
  | k + 1, acc => do
    if ← try? close then return acc.reverse
    sym ","
    let x ← g
    sepGo g close k (x :: acc)

def sepBy {α : Type} (g : Dec α) (close : String) : Dec (List α) := do
  if ← try? close then return []
  let x ← g
  sepGo g close (← fuel) [x]

def putSep {α : Type} (p : α → String → String) : List α → String → String
  | [] => fun s => s
  | [x] => p x
  | x :: xs => seq (p x) (seq (lit ", ") (putSep p xs))

def putList {α : Type} (p : α → String → String) (xs : List α) : String → String :=
  seq (lit "[") (seq (putSep p xs) (lit "]"))

def getList {α : Type} (g : Dec α) : Dec (List α) := do sym "["; sepBy g "]"

def getArray {α : Type} (g : Dec α) : Dec (Array α) := do sym "#"; return (← getList g).toArray

def putOption {α : Type} (p : α → String → String) : Option α → String → String
  | none => lit "none"
  | some x => seq (lit "(some ") (seq (p x) (lit ")"))

def getOption {α : Type} (g : Dec α) : Dec (Option α) := do
  if ← try? "none" then return none
  sym "("; sym "some"
  let x ← g
  sym ")"
  return some x

def putPair {α β : Type} (p : α → String → String) (q : β → String → String) (x : α × β) : String → String :=
  seq (lit "(") (seq (p x.1) (seq (lit ", ") (seq (q x.2) (lit ")"))))

def getPair {α β : Type} (g : Dec α) (h : Dec β) : Dec (α × β) := do
  sym "("
  let x ← g
  sym ","
  let y ← h
  sym ")"
  return (x, y)

def close : Dec Unit := sym ")"

def fields (fs : List (Option (String × String))) : String → String :=
  lit ("{" ++ ", ".intercalate (fs.filterMap id |>.map fun (n, v) => n ++ " := " ++ v) ++ "}")

@[inline] def req (n v : String) : Option (String × String) := some (n, v)

@[inline] def opt (n v d : String) : Option (String × String) := if v == d then none else some (n, v)

def fieldAt (first : Bool) (n : String) : Dec Bool := fun b i =>
  let j := skip b i
  let j := if first then some j else if at? b j "," then some (skip b (j + 1)) else none
  match j with
  | none => .ok (false, i)
  | some j =>
    let k := span isIdent b j
    if k > j && (b.extract j k).data == n.toUTF8.data then
      let l := skip b k
      if at? b l ":=" then .ok (true, l + 2) else .ok (false, i)
    else .ok (false, i)

def fieldReq {α : Type} (first : Bool) (n : String) (g : Dec α) : Dec (α × Bool) := do
  unless ← fieldAt first n do Dec.fail s!"field {n} :="
  return (← g, false)

def fieldOpt {α : Type} (first : Bool) (n : String) (g : Dec α) : Dec (Option α × Bool) := do
  if ← fieldAt first n then return (some (← g), false) else return (none, first)

instance : Text Nat := ⟨fun n => lit (toString n), fun _ => nat⟩

instance : Text Int := ⟨fun n => lit (toString n), fun _ => int⟩

instance : Text Bool := ⟨fun b => lit (if b then "true" else "false"), fun _ => do
  match ← ident with
  | "true" => pure true
  | "false" => pure false
  | _ => Dec.fail "true or false"⟩

instance : Text Unit := ⟨fun _ => lit "()", fun _ => do sym "("; sym ")"⟩

instance : Text String := ⟨fun s => lit (quote s), fun _ => str⟩

instance : Text UInt8 := ⟨fun n => lit (toString n), fun _ => do return UInt8.ofNat (← nat)⟩
instance : Text UInt16 := ⟨fun n => lit (toString n), fun _ => do return UInt16.ofNat (← nat)⟩
instance : Text UInt32 := ⟨fun n => lit (toString n), fun _ => do return UInt32.ofNat (← nat)⟩
instance : Text UInt64 := ⟨fun n => lit (toString n), fun _ => do return UInt64.ofNat (← nat)⟩

def hexOf (b : ByteArray) : String := b.data.foldl (fun s x => s ++ hex2 x.toNat) ""

def hexGo (b : ByteArray) : Nat → Nat → ByteArray → Except Err (ByteArray × Nat)
  | 0, i, _ => .error ⟨i, "a closing '\"'"⟩
  | k + 1, i, acc =>
    if byteAt b i == 34 then .ok (acc, i + 1) else
    match unhex (byteAt b i), unhex (byteAt b (i + 1)) with
    | some h, some l => hexGo b k (i + 2) (acc.push (16 * h + l).toUInt8)
    | _, _ => .error ⟨i, "two hex digits"⟩

instance : Text ByteArray := ⟨fun b => lit ("x\"" ++ hexOf b ++ "\""), fun _ b i =>
  let i := skip b i
  if at? b i "x\"" then hexGo b (b.size - i) (i + 2) .empty else .error ⟨i, "x\"HEX\""⟩⟩

def bare (s : String) : Bool :=
  match s.toUTF8.data.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdent

def putName : Lean.Name → String → String
  | .anonymous => lit "()"
  | .str .anonymous s => lit (if bare s then s else quote s)
  | .num .anonymous k => lit (toString k)
  | .str p s => seq (putName p) (lit ("." ++ if bare s then s else quote s))
  | .num p k => seq (putName p) (lit ("." ++ toString k))

def compStart (c : UInt8) : Bool := isIdent c || c == 34

def nameGo (acc : Lean.Name) : Nat → Dec Lean.Name
  | 0 => Dec.fail "a shorter name"
  | k + 1 => fun b i =>
    let c := byteAt b i
    let comp : Except Err (Lean.Name × Nat) :=
      if c == 34 then (str b i).map fun (s, j) => (.str acc s, j)
      else if isDigit c then (nat b i).map fun (n, j) => (.num acc n, j)
      else (ident b i).map fun (s, j) => (.str acc s, j)
    match comp with
    | .error e => .error e
    | .ok (n, j) => if byteAt b j == 46 && compStart (byteAt b (j + 1)) then nameGo n k b (j + 1) else .ok (n, j)

def getName : Dec Lean.Name := do
  if ← try? "()" then return .anonymous
  ws
  if !compStart (← peekByte) then Dec.fail "a name"
  nameGo .anonymous (← fuel)

instance : Text Lean.Name := ⟨putName, fun _ => getName⟩

instance {α : Type} [Text α] : Text (List α) := ⟨putList Text.put, fun n => getList (Text.get n)⟩
instance {α : Type} [Text α] : Text (Array α) := ⟨fun xs => seq (lit "#") (putList Text.put xs.toList), fun n => getArray (Text.get n)⟩
instance {α : Type} [Text α] : Text (Option α) := ⟨putOption Text.put, fun n => getOption (Text.get n)⟩
instance {α β : Type} [Text α] [Text β] : Text (α × β) := ⟨putPair Text.put Text.put, fun n => getPair (Text.get n) (Text.get n)⟩

def lineCol (b : ByteArray) (pos : Nat) : Nat × Nat :=
  (List.range (min pos b.size)).foldl (fun (l, c) k => if byteAt b k == 10 then (l + 1, 1) else (l, c + 1)) (1, 1)

def Err.render (b : ByteArray) (e : Err) : String :=
  let (l, c) := lineCol b e.pos
  let rest := (String.fromUTF8? (b.extract e.pos (min b.size (e.pos + 40)))).getD ""
  s!"{l}:{c}: expected {e.want}, found {quote ((rest.splitOn "\n").headD "")}"

def run {α : Type} (g : Dec α) (b : ByteArray) : Except String α :=
  match (do let x ← g; ws; pure x) b 0 with
  | .ok (x, j) => if j ≥ b.size then .ok x else .error (Err.render b ⟨j, "the end of the text"⟩)
  | .error e => .error (e.render b)

def val {α : Type} [Text α] : Dec α := do Text.get (← fuel)

def encode {α : Type} [Text α] (x : α) : String := Text.put x ""

def decode {α : Type} [Text α] (s : String) : Except String α :=
  let b := s.toUTF8
  run (Text.get (b.size + 1)) b

end Gear.Text
