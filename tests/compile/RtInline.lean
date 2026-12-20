import Leaner.Annot.Expect
@[noinline, expect decl,
  herr "^inline\tltS\tHplRt\\.String\\.lt\tinlined\tsize=[0-9]+$" under "--decl ltS --runtime leaner -Z allow-rt --explain",
  herr "^inline\tltS\tHplRt\\.Loop\\.upLt\\._at_\\.HplRt\\.String\\.lt\\.spec_[0-9]+\\._redArg\t" under "--decl ltS --runtime leaner -Z allow-rt --explain",
  noc "Id_instMonad|lean_alloc_closure|lean_apply_" in "." under "--decl ltS --runtime leaner -Z allow-rt --explain",
  herr "^inline\teqS\tHplRt\\.String\\.decEq\tinlined\tsize=[0-9]+$" under "--decl eqS --runtime leaner -Z allow-rt --explain",
  herr "^inline\tpushX\tHplRt\\.String\\.push\tkept\talways_inline in C" under "--decl pushX --explain",
  herr "^inline\tpushX\tHplRt\\.String\\.push\tkept\talways_inline in C" under "--decl pushX --runtime leaner -Z allow-rt --explain",
  herr "^inline\tgetS\t" under "--decl getS --explain" × 0,
  herr "^inline\tbpush\t" under "--decl bpush --explain" × 0]
def pushX (s : String) : String := s.push 'x'
@[noinline, expect decl] def ltS (a b : String) : Bool := a < b
@[noinline, expect decl] def eqS (a b : String) : Bool := a == b
@[noinline, expect decl] def getS (s : String) (i : Nat) : Char := String.Pos.Raw.get s ⟨i⟩
@[noinline, expect decl] def bpush (b : ByteArray) (x : UInt8) : ByteArray := b.push x
