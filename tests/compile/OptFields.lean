import Leaner.Annot.Expect
structure Out where
  code : Nat
  text : String
  deriving Repr

structure Row where
  name : String
  hc : Option String := none
  cwd : Option String := none
  last : Option Int := none
  ctx : Option Int := some 0
  started : Option Int := none
  load : Option Float := none
  out : Option Out := none
  role : Option String := none
  deriving Repr

@[noinline] def touch (rows : List Row) (name : String) (cwd here : Option String) (now : Int) : List Row :=
  if rows.any (·.name == name) then rows
  else rows ++ [{ name, cwd, last := some now, started := some now, hc := here }]

@[noinline] def reopen (r : Row) (now : Int) : Row :=
  { r with last := some now, started := none, role := none, load := none, out := none }

@[noinline] def gauge (r : Row) (x : Float) (o : Out) : Row :=
  { r with load := some x, out := some o, cwd := none, ctx := none }
inductive Val
  | null
  | int (i : Int)
  | text (s : String)
  deriving Repr

structure Ev where
  id : Nat
  agent : Option String := none
  kind : Option String := none
  path : Option String := none
  data : Option String := none
  deriving DecidableEq, Repr

@[noinline] def fill (e : Ev) (xs : Array (Except String (Option String))) : Ev :=
  match xs[0]!, xs[1]! with
  | .ok a, .ok b => { e with agent := a, path := b }
  | _, _ => e

@[noinline] def enc (e : Ev) (n : Int) : Array Val := #[.text (toString e.id), .int n, .null]

@[noinline] partial def oi : Val → Except String (Option Int)
  | .null => .ok none
  | .int i => .ok (some i)
  | .text s => if s.length > 1 then oi (.int s.length) else .error s!"not an integer: '{s}'"

@[noinline] def oid (v : Val) : Nat := match oi v with
  | .ok (some i) => i.toNat
  | _ => 0

@[expect run,
  c "^/\\* Out \\*/$",
  noc "^/\\* Row \\*/$",
  c "^(LEAN_EXPORT|static) .*[ *]l_fill(__[0-9a-f]+)?\\(.*\\{$",
  c "^(LEAN_EXPORT|static) .*[ *]l_enc(__[0-9a-f]+)?\\(.*\\{$",
  noc "hpl_v[0-9]*_(box|unbox)" from "^(LEAN_EXPORT|static) .*[ *]l_fill(__[0-9a-f]+)?\\(.*\\{$" until "^}",
  noc "hpl_v[0-9]*_(box|unbox)" from "^(LEAN_EXPORT|static) .*[ *]l_enc(__[0-9a-f]+)?\\(.*\\{$" until "^}",
  noc "^/\\* Ev \\*/$",
  c "^(LEAN_EXPORT|static) .*[ *]hpl_l_oi(__[0-9a-f]+)?\\(.*\\{$",
  c "^(LEAN_EXPORT|static) .*[ *]l_oi(__[0-9a-f]+)?\\(.*\\{$",
  c "switch \\(lean_(obj_tag|is_scalar)\\(x_0\\)\\)" from "^(LEAN_EXPORT|static) .*[ *]l_oi(__[0-9a-f]+)?\\(.*\\{$" until "^}",
  noc "hpl_v[0-9]*_unboxm?\\(x_0\\)" from "^(LEAN_EXPORT|static) .*[ *]l_oi(__[0-9a-f]+)?\\(.*\\{$" until "^}",
  c "^static const struct [^=]* (l_oi___k[0-9_]+) = " "…" "= \\(lean_object\\*\\)&\\1;$" in "^oi$"]
def main414 : IO Unit := do
  let e : Ev := { id := 4, kind := some "k" }
  let f := fill e #[.ok (some "me"), .ok none]
  IO.println (repr f)
  IO.println (repr (fill e #[.ok none, .error "bad"]))
  IO.println (decide (f = e) || decide (f = f))
  IO.println (repr (enc f (-2)))
  IO.println s!"{oid (.int 7)} {oid .null} {oid (.text "x")} {repr (oi (.text "y"))} {repr (oi (.text "yes"))} {repr (oi .null)}"

def main : IO Unit := do
  let rows := touch (touch (touch [] "a" (some "/x") none 5) "b" none (some "t1") (-7)) "a" none none 9
  for r in rows do
    IO.println (repr r)
    IO.println (repr (reopen r 11))
    IO.println (repr (gauge (reopen r 12) 1.5 { code := 3, text := "ok" }))
  main414
