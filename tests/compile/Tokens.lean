import Leaner.Annot.Expect
structure Token where
  kind : UInt8
  start : Nat
  stop : Nat
  val : UInt64
deriving Inhabited

def isLetter (c : UInt8) : Bool := 97 ≤ c && c ≤ 122
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

@[noinline, expect decl,
  c "lean_byte_array_size" in "^.*scanIdent\\._hpl_fast(\\._hpl)?$",
  noc "lean_is_scalar\\(x_2\\) &&" in "^.*scanIdent\\._hpl_fast(\\._hpl)?$",
  c "^LEAN_EXPORT hpl_s[0-9]* [a-zA-Z_0-9]*\\(lean_object\\* x_0, size_t x_[0-9]*, size_t x_[0-9]*, uint64_t" in "^.*scanIdent\\._hpl_fast(\\._hpl)?$"]
partial def scanIdent (buf : ByteArray) (start pos : Nat) (h : UInt64) : Token :=
  if pos < buf.size && isLetter buf[pos]! then scanIdent buf start (pos + 1) (h * 31 + buf[pos]!.toUInt64)
  else { kind := 1, start, stop := pos, val := h }

@[noinline, expect decl] partial def scanNum (buf : ByteArray) (start pos : Nat) (v : UInt64) : Token :=
  if pos < buf.size && isDigit buf[pos]! then scanNum buf start (pos + 1) (v * 10 + (buf[pos]! - 48).toUInt64)
  else { kind := 2, start, stop := pos, val := v }

@[noinline, expect decl,
  noc "(lean|hpl)_alloc_ctor" in "^.*next\\._hpl(\\._hpl)?$"]
partial def next (buf : ByteArray) (pos : Nat) : Token :=
  if pos >= buf.size then { kind := 0, start := pos, stop := pos, val := 0 }
  else
    let c := buf[pos]!
    if c == 32 then next buf (pos + 1)
    else if isLetter c then scanIdent buf pos pos 7
    else if isDigit c then scanNum buf pos pos 0
    else { kind := 3, start := pos, stop := pos + 1, val := c.toUInt64 }

@[noinline, expect decl,
  c " = l_next___hpl__fast\\(" in "^.*lex\\._hpl_fast(\\._hpl)?$",
  c " = x_[0-9]+ - x_[0-9]+;$" in "^.*lex\\._hpl_fast(\\._hpl)?$",
  noc "lean_nat_|lean_uint64_of_nat|(lean|hpl)_(inc|dec)" in "^.*lex\\._hpl_fast(\\._hpl)?$",
  c "lean_nat_sub" in "^.*lex\\._hpl_slow(\\._hpl)?$",
  noc ">= x_[0-9]* \\?" in "^.*lex\\._hpl_fast(\\._hpl)?$"]
partial def lex (buf : ByteArray) (pos : Nat) (acc : UInt64) : UInt64 :=
  let t := next buf pos
  if t.kind == 0 then acc
  else lex buf t.stop (acc * 1000003 + t.val + t.kind.toUInt64 + (t.stop - t.start).toUInt64)

@[noinline, expect decl] def tokens (buf : ByteArray) (pos n : Nat) : List (Nat × Nat × UInt64) := Id.run do
  let mut out := []
  let mut p := pos
  for _ in [0:n] do
    let t := next buf p
    out := (t.start, t.stop, t.val) :: out
    p := t.stop
  return out.reverse

@[expect run] def main (args : List String) : IO UInt32 := do
  let z := args.length
  let text := "foo 12 bar+baz 007 (x1) zz".toUTF8
  let empty := ByteArray.empty
  IO.println s!"lex {lex text z 0} {lex text (3 + z) 5} {lex empty z 1} {lex text (text.size + z) 9}"
  IO.println s!"lex big {lex text (2^63 - 1 + z) 3} {lex text (2^63 + z) 3} {lex text (2^64 + z) 3} {lex text (2^70 + 7 + z) 3}"
  IO.println s!"next {(next text z).stop} {(next text (2^63 + z)).start} {(next text (2^64 + z)).stop} {(next empty z).kind}"
  IO.println s!"tokens {tokens text z 12} {tokens text (2^64 + z) 2}"
  return 0
