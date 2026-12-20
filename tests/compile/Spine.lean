import tests.compile.SpineLib
import Leaner.Annot
import Leaner.Annot.Expect

@[noinline, expect decl] def incAll (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs

@[noinline, expect decl] def mirror (t : unique T) : unique T :=
  match t with
  | .leaf => .leaf
  | .node l v r => .node (mirror r) v (mirror l)

@[noinline, expect decl] def bumpCopy (l : List UInt64) : List UInt64 := incAll (copy l)

@[noinline, expect decl] def dropFirst (l : unique (List (Array Nat))) : unique (List (Array Nat)) :=
  match l with
  | [] => []
  | [a] => [a]
  | a :: _ :: bs => a :: dropFirst bs

@[expect run, leanlib "SpineLib", flags "-T" "certify",
  c "x_0 = hpl_ensure_spine\\(x_0, " in "fn:^(LEAN_EXPORT|static) lean_object\\* l_incAll\\(",
  c "x_0 = hpl_ensure_spine\\(x_0, " in "fn:^(LEAN_EXPORT|static) lean_object\\* l_mirror\\(",
  c "x_0 = hpl_ensure_spine\\(x_0, " in "fn:^(LEAN_EXPORT|static) lean_object\\* l_dropFirst\\(",
  c "= hpl_ensure_spine\\(\\(lean_inc\\(|= hpl_ensure_spine\\(x_[0-9]*, \\(const",
  c "lean_ctor_set" in "^incAll(\\._hpl)?$",
  noc "lean_is_exclusive|(lean|hpl)_alloc_ctor|lean_inc|(lean|hpl)_dec" in "^incAll(\\._hpl)?$",
  variant "-Z disable=consteval,extract",
  mutant "" under "-T mutant-unique=ensure",
  mutant "" under "-T mutant-unique=ensure -Z disable=consteval,extract"]
def main (args : List String) : IO Unit := spineShared incAll bumpCopy mirror dropFirst (args.length.toUInt64 + 1)
