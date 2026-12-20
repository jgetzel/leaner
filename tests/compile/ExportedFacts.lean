import Leaner.Annot.Expect
@[noinline] def e0 (n : Nat) (p : UInt64) (q : Array α) (_r : Bool) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  let mut m : UInt64 := p
  for i in [0:n] do
    let a0 := acc.set! (i % 3) (m.toNat % 35)
    m := m ^^^ 3
    if q.isEmpty then
      break
    let _a1 := a0.push (m.toNat % 35)
    m := m * 5
    acc := (if i % 4 == 0 then acc else acc.push (i + 2))
  return acc

@[expect run, flags "--decl" "e0" "-Z" "disable=proj-uniq",
  c "^static [^;]*e0_spec__0___redArg___hpl__r(___hpl__[tu])?\\([^;]*\\{$" × 3,
  noc "_inc(_n)?\\(|lean_ctor_get" in "fn:^static [^;]*e0_spec__0___redArg___hpl__r(___hpl__[tu])?\\(",
  noc "hpl_ensure_exclusive\\(|^return [^;]*___hpl_u\\(" in "fn:^static [^;]*e0_spec__0___redArg___hpl__r(___hpl__[tu])?\\(",
  c "^/\\* hpl: e0\\._redArg \\*/$" "…"
    " = (hpl_l_[A-Za-z0-9_]+e0_spec__0___redArg___hpl__t___hpl__cp__[0-9]+)\\(" "…"
    "^static [^;]* \\1\\(" "…" "^return \\1___hpl__fast\\(" "…"
    "^static [^;]* \\1___hpl__fast\\(" "…" "hpl_nc_lean_array_push\\(",
  c "^LEAN_EXPORT [^;]*e0_spec__0___redArg___hpl__r(___hpl__[tu]|__[0-9a-f]+)?\\([^;]*\\{$" under "-Z disable=dead" × 3,
  noc "_inc(_n)?\\(|lean_ctor_get" in "fn:^LEAN_EXPORT [^;]*e0_spec__0___redArg___hpl__r(___hpl__[tu]|__[0-9a-f]+)?\\(" under "-Z disable=dead",
  c "^x_3 = hpl_ensure_exclusive\\(x_3\\);$" "^return [^;]*___hpl_u\\([^;]*, x_3\\);$"
    in "fn:^LEAN_EXPORT [^;]*e0_spec__0___redArg___hpl__r(___hpl__[tu]|__[0-9a-f]+)?\\(" under "-Z disable=dead" × 3]
def main (args : List String) : IO Unit := do
  let a : Array UInt64 := #[args.length.toUInt64]
  IO.println s!"{e0 10 7 a false} {e0 9 3 a.pop true} {e0 12 5 a true}"
